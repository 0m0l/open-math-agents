import OMAStatements.S_mo_374712

open OMA.S_mo_374712

namespace OMA_mo_374712_Proof

open scoped Polynomial Topology Matrix

/-!
## Part 1: Algebraic Normality of the Brieskorn Hypersurface

We prove that `brieskornPoly = X_0^2 + X_1^2 + X_2^2 + X_3^3` is irreducible, that its
coordinate ring `coordRing` is an integrally closed integral domain, and that every
localization of `coordRing` at a prime ideal is integrally closed.
-/

section Normality

private abbrev R4 := MvPolynomial (Fin 4) ℂ
private abbrev R2 := Polynomial (Polynomial ℂ)
private abbrev R3 := Polynomial R2
private abbrev B4 := Polynomial R3

noncomputable local instance instCommRingR2 : CommRing R2 := Polynomial.commRing
noncomputable local instance instCommRingR3 : CommRing R3 := Polynomial.commRing
noncomputable local instance instCommRingB4 : CommRing B4 := Polynomial.commRing
local instance instIsDomainR2 : IsDomain R2 := inferInstance
local instance instIsDomainR3 : IsDomain R3 := inferInstance
local instance instIsDomainB4 : IsDomain B4 := inferInstance

private noncomputable def x3 : R3 := Polynomial.X
private noncomputable def z2 : R2 := Polynomial.X
private noncomputable def w2 : R2 := Polynomial.C Polynomial.X
private noncomputable def z3 : R3 := Polynomial.C z2
private noncomputable def w3 : R3 := Polynomial.C w2

private noncomputable def polyQ : R4 :=
  MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 3

private noncomputable def polyQ4 : B4 :=
  Polynomial.C x3 * Polynomial.X + Polynomial.C (z3 ^ 2 + w3 ^ 3)

private noncomputable def coordChangeFwd : R4 →ₐ[ℂ] R4 :=
  MvPolynomial.aeval fun i : Fin 4 => match i with
    | ⟨0, _⟩ => (1 / 2 : ℂ) • (MvPolynomial.X 0 + MvPolynomial.X 1)
    | ⟨1, _⟩ => (-Complex.I / 2 : ℂ) • (MvPolynomial.X 0 - MvPolynomial.X 1)
    | ⟨2, _⟩ => MvPolynomial.X 2
    | ⟨3, _⟩ => MvPolynomial.X 3

private noncomputable def coordChangeInv : R4 →ₐ[ℂ] R4 :=
  MvPolynomial.aeval fun i : Fin 4 => match i with
    | ⟨0, _⟩ => MvPolynomial.X 0 + Complex.I • MvPolynomial.X 1
    | ⟨1, _⟩ => MvPolynomial.X 0 - Complex.I • MvPolynomial.X 1
    | ⟨2, _⟩ => MvPolynomial.X 2
    | ⟨3, _⟩ => MvPolynomial.X 3

private noncomputable def coordChangeEquiv : R4 ≃ₐ[ℂ] R4 :=
  AlgEquiv.ofAlgHom coordChangeFwd coordChangeInv
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · show coordChangeFwd (coordChangeInv (MvPolynomial.X 0)) = MvPolynomial.X 0
        have h1 : Complex.I * (-Complex.I / 2) = (1 / 2 : ℂ) := by
          ring_nf; rw [Complex.I_sq]; ring
        simp only [coordChangeFwd, coordChangeInv, MvPolynomial.aeval_X, map_add, map_smul,
          smul_add, smul_sub, smul_smul, h1]
        module
      · show coordChangeFwd (coordChangeInv (MvPolynomial.X 1)) = MvPolynomial.X 1
        have h1 : Complex.I * (-Complex.I / 2) = (1 / 2 : ℂ) := by
          ring_nf; rw [Complex.I_sq]; ring
        simp only [coordChangeFwd, coordChangeInv, MvPolynomial.aeval_X, map_sub, map_smul,
          smul_add, smul_sub, smul_smul, h1]
        module
      · show coordChangeFwd (coordChangeInv (MvPolynomial.X 2)) = MvPolynomial.X 2
        simp [coordChangeFwd, coordChangeInv]
      · show coordChangeFwd (coordChangeInv (MvPolynomial.X 3)) = MvPolynomial.X 3
        simp [coordChangeFwd, coordChangeInv])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · show coordChangeInv (coordChangeFwd (MvPolynomial.X 0)) = MvPolynomial.X 0
        simp only [coordChangeFwd, coordChangeInv, MvPolynomial.aeval_X, map_add, map_smul,
          smul_add, smul_sub, smul_smul]
        module
      · show coordChangeInv (coordChangeFwd (MvPolynomial.X 1)) = MvPolynomial.X 1
        have h1 : (-Complex.I / 2 : ℂ) * Complex.I = (1 / 2 : ℂ) := by
          ring_nf; rw [Complex.I_sq]; ring
        simp only [coordChangeFwd, coordChangeInv, MvPolynomial.aeval_X, map_sub, map_smul,
          smul_add, smul_sub, smul_smul, h1]
        module
      · show coordChangeInv (coordChangeFwd (MvPolynomial.X 2)) = MvPolynomial.X 2
        simp [coordChangeFwd, coordChangeInv]
      · show coordChangeInv (coordChangeFwd (MvPolynomial.X 3)) = MvPolynomial.X 3
        simp [coordChangeFwd, coordChangeInv])

private lemma coordChangeEquiv_brieskorn : coordChangeEquiv brieskornPoly = polyQ := by
  simp only [coordChangeEquiv, AlgEquiv.ofAlgHom_apply, coordChangeFwd, brieskornPoly, polyQ,
    map_add, map_pow, MvPolynomial.aeval_X, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  have hI : (-Complex.I / 2 : ℂ) ^ 2 = -(1 / 4 : ℂ) := by
    ring_nf; rw [Complex.I_sq]; ring
  have hhalf : (1 / 2 : ℂ) ^ 2 = (1 / 4 : ℂ) := by norm_num
  have hC1 : (MvPolynomial.C (1 / 2 : ℂ) : R4) ^ 2 = MvPolynomial.C (1 / 4 : ℂ) := by
    rw [← map_pow, hhalf]
  have hC2 : (MvPolynomial.C (-Complex.I / 2 : ℂ) : R4) ^ 2 = MvPolynomial.C (-(1 / 4 : ℂ)) := by
    rw [← map_pow, hI]
  calc
    ((MvPolynomial.C (1 / 2 : ℂ) : R4) * (MvPolynomial.X 0 + MvPolynomial.X 1)) ^ 2 +
        ((MvPolynomial.C (-Complex.I / 2 : ℂ) : R4) * (MvPolynomial.X 0 - MvPolynomial.X 1)) ^ 2 +
        (MvPolynomial.X 2 : R4) ^ 2 + (MvPolynomial.X 3 : R4) ^ 3
      = MvPolynomial.C (1 / 4 : ℂ) * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2 +
        MvPolynomial.C (-(1 / 4 : ℂ)) * (MvPolynomial.X 0 - MvPolynomial.X 1) ^ 2 +
        MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 3 := by
          rw [mul_pow, mul_pow, hC1, hC2]
    _ = (MvPolynomial.C (1 / 4 : ℂ) + MvPolynomial.C (-(1 / 4 : ℂ))) *
          (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) +
        (MvPolynomial.C (1 / 4 : ℂ) - MvPolynomial.C (-(1 / 4 : ℂ))) *
          (2 * MvPolynomial.X 0 * MvPolynomial.X 1) +
        MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 3 := by ring
    _ = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 3 := by
        rw [← map_add, ← map_sub]
        have ha : (1 / 4 : ℂ) + -(1 / 4 : ℂ) = 0 := by norm_num
        have hb : (1 / 4 : ℂ) - -(1 / 4 : ℂ) = 1 / 2 := by norm_num
        rw [ha, hb, map_zero, zero_mul, zero_add]
        have hc : (MvPolynomial.C (1 / 2 : ℂ) : R4) * 2 = 1 := by
          have : (2 : R4) = MvPolynomial.C (2 : ℂ) := (map_ofNat MvPolynomial.C 2).symm
          rw [this, ← map_mul]; norm_num
        calc (MvPolynomial.C (1 / 2 : ℂ) : R4) * (2 * MvPolynomial.X 0 * MvPolynomial.X 1) +
              MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 3
            = (MvPolynomial.C (1 / 2 : ℂ) * 2) * (MvPolynomial.X 0 * MvPolynomial.X 1) +
              MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 3 := by ring
          _ = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 3 := by
              rw [hc, one_mul]

private noncomputable def r4ToB4 : R4 →+* B4 :=
  MvPolynomial.eval₂Hom
    (Polynomial.C.comp (Polynomial.C.comp (Polynomial.C.comp Polynomial.C)))
    (fun i : Fin 4 => match i with
      | ⟨0, _⟩ => Polynomial.C x3
      | ⟨1, _⟩ => Polynomial.X
      | ⟨2, _⟩ => Polynomial.C z3
      | ⟨3, _⟩ => Polynomial.C w3)

private noncomputable def polyCToR4 : Polynomial ℂ →+* R4 :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 3)

private noncomputable def r2ToR4 : R2 →+* R4 :=
  Polynomial.eval₂RingHom polyCToR4 (MvPolynomial.X 2)

private noncomputable def r3ToR4 : R3 →+* R4 :=
  Polynomial.eval₂RingHom r2ToR4 (MvPolynomial.X 0)

private noncomputable def b4ToR4 : B4 →+* R4 :=
  Polynomial.eval₂RingHom r3ToR4 (MvPolynomial.X 1)

private lemma b4ToR4_comp_r4ToB4 : b4ToR4.comp r4ToB4 = RingHom.id R4 := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [b4ToR4, r3ToR4, r2ToR4, polyCToR4, r4ToB4]
  · intro i
    fin_cases i <;> simp [b4ToR4, r3ToR4, r2ToR4, polyCToR4, r4ToB4, x3, z3, w3, z2, w2]

private lemma r4ToB4_comp_b4ToR4 : r4ToB4.comp b4ToR4 = RingHom.id B4 := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · apply Polynomial.ringHom_ext'
        · ext c
          simp [b4ToR4, r3ToR4, r2ToR4, polyCToR4, r4ToB4]
        · simp [b4ToR4, r3ToR4, r2ToR4, polyCToR4, r4ToB4, w3, w2]
      · simp [b4ToR4, r3ToR4, r2ToR4, polyCToR4, r4ToB4, z3, z2]
    · simp [b4ToR4, r3ToR4, r2ToR4, polyCToR4, r4ToB4, x3]
  · simp [b4ToR4, r3ToR4, r2ToR4, polyCToR4, r4ToB4]

private noncomputable def r4EquivB4 : R4 ≃+* B4 :=
  RingEquiv.ofRingHom r4ToB4 b4ToR4 r4ToB4_comp_b4ToR4 b4ToR4_comp_r4ToB4

private lemma r4EquivB4_polyQ : r4EquivB4 polyQ = polyQ4 := by
  simp [r4EquivB4, r4ToB4, polyQ, polyQ4]
  ring

private noncomputable def coordRingEquivB :
    coordRing ≃+* (B4 ⧸ Ideal.span ({polyQ4} : Set B4)) :=
  let e : R4 ≃+* B4 := coordChangeEquiv.toRingEquiv.trans r4EquivB4
  have he : e brieskornPoly = polyQ4 := by
    show r4EquivB4 (coordChangeEquiv brieskornPoly) = polyQ4
    rw [coordChangeEquiv_brieskorn, r4EquivB4_polyQ]
  Ideal.quotientEquiv (Ideal.span {brieskornPoly}) (Ideal.span {polyQ4}) e (by
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun x => Ideal.span ({x} : Set B4)) he.symm)

private abbrev L3 := Localization.Away x3

private lemma x3_ne_zero : x3 ≠ 0 := Polynomial.X_ne_zero

private lemma powers_x3_le_nzd : Submonoid.powers x3 ≤ nonZeroDivisors R3 := by
  rintro _ ⟨n, rfl⟩
  rw [mem_nonZeroDivisors_iff_ne_zero]
  exact pow_ne_zero n x3_ne_zero

private lemma isDomain_L3 : IsDomain L3 :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers x3) (S := L3) powers_x3_le_nzd

private lemma isIntegrallyClosed_L3 : IsIntegrallyClosed L3 := by
  have : IsIntegrallyClosed R3 := UniqueFactorizationMonoid.instIsIntegrallyClosed
  exact isIntegrallyClosed_of_isLocalization L3 (Submonoid.powers x3) powers_x3_le_nzd

private noncomputable def phiL : B4 →+* L3 :=
  Polynomial.eval₂RingHom (algebraMap R3 L3)
    (-(algebraMap R3 L3 (z3 ^ 2 + w3 ^ 3)) * IsLocalization.Away.invSelf x3)

private lemma phiL_polyQ4 : phiL polyQ4 = 0 := by
  simp only [phiL, polyQ4, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_X]
  calc algebraMap R3 L3 x3 * (-(algebraMap R3 L3 (z3 ^ 2 + w3 ^ 3)) *
          IsLocalization.Away.invSelf x3) + algebraMap R3 L3 (z3 ^ 2 + w3 ^ 3)
      = -(algebraMap R3 L3 (z3 ^ 2 + w3 ^ 3)) *
          (algebraMap R3 L3 x3 * IsLocalization.Away.invSelf x3) +
          algebraMap R3 L3 (z3 ^ 2 + w3 ^ 3) := by ring
    _ = 0 := by rw [IsLocalization.Away.mul_invSelf]; ring

private lemma z2_sq_add_w2_cube_ne_zero : z2 ^ 2 + w2 ^ 3 ≠ 0 := by
  intro h
  have hc := congrArg (fun p : R2 => p.coeff 2) h
  rw [Polynomial.coeff_add, Polynomial.coeff_zero] at hc
  have h1 : (z2 ^ 2 : R2).coeff 2 = 1 := by simp [z2, Polynomial.coeff_X_pow]
  have h2 : (w2 ^ 3 : R2).coeff 2 = 0 := by
    rw [w2, ← map_pow, Polynomial.coeff_C]
    simp
  rw [h1, h2, add_zero] at hc
  exact one_ne_zero hc

private lemma normal_form_mod_Q4 (f : B4) :
    ∃ (a : R3) (b : Polynomial R2),
      f - (Polynomial.C a + Polynomial.X * b.map Polynomial.C) ∈
        Ideal.span ({polyQ4} : Set B4) := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases hf0 : f = 0
    · refine ⟨0, 0, ?_⟩
      simp [hf0]
    · cases n with
      | zero =>
        refine ⟨f.coeff 0, 0, ?_⟩
        rw [Polynomial.eq_C_of_natDegree_eq_zero hn]
        simp
      | succ m =>
        let c : R3 := f.leadingCoeff
        let c0 : R2 := c.coeff 0
        let q : R3 := c.divX
        have hc : x3 * q + Polynomial.C c0 = c := Polynomial.X_mul_divX_add c
        let g : B4 := f - Polynomial.C (Polynomial.C c0) * Polynomial.X ^ (m + 1) -
          Polynomial.C q * Polynomial.X ^ m * polyQ4
        have hg_deg : g.natDegree ≤ m := by
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_
          intro k hk
          have hk_ge : m + 1 ≤ k := hk
          have hf_coeff : f.coeff k = if k = m + 1 then c else 0 := by
            split_ifs with hkeq
            · subst hkeq
              exact hn ▸ Polynomial.coeff_natDegree
            · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have h1 : (Polynomial.C (Polynomial.C c0) * Polynomial.X ^ (m + 1)).coeff k =
              if k = m + 1 then Polynomial.C c0 else 0 :=
            Polynomial.coeff_C_mul_X_pow (Polynomial.C c0) (m + 1) k
          have hq_exp : Polynomial.C q * Polynomial.X ^ m * polyQ4 =
              Polynomial.C (x3 * q) * Polynomial.X ^ (m + 1) +
              Polynomial.C (q * (z3 ^ 2 + w3 ^ 3)) * Polynomial.X ^ m := by
            simp only [polyQ4, map_mul]
            ring
          have h2 : (Polynomial.C q * Polynomial.X ^ m * polyQ4).coeff k =
              if k = m + 1 then x3 * q else 0 := by
            rw [hq_exp, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
              Polynomial.coeff_C_mul_X_pow]
            have hkm : k ≠ m := by omega
            simp only [hkm, ↓reduceIte, add_zero]
          simp only [g, Polynomial.coeff_sub, hf_coeff, h1, h2]
          split_ifs
          · rw [← hc]; ring
          · ring
        obtain ⟨a, b, hab⟩ := ih g.natDegree (by omega) g rfl
        refine ⟨a, b + Polynomial.C c0 * Polynomial.X ^ m, ?_⟩
        have hstep : f - (Polynomial.C a + Polynomial.X *
              (b + Polynomial.C c0 * Polynomial.X ^ m).map Polynomial.C) =
            (g - (Polynomial.C a + Polynomial.X * b.map Polynomial.C)) +
              Polynomial.C q * Polynomial.X ^ m * polyQ4 := by
          simp only [g, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.map_pow, Polynomial.map_X]
          ring
        rw [hstep]
        exact Ideal.add_mem _ hab
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton polyQ4)))

private lemma ker_phiL : RingHom.ker phiL = Ideal.span ({polyQ4} : Set B4) := by
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker] at hf
    obtain ⟨a, b, hab⟩ := normal_form_mod_Q4 f
    have hphi_ab : phiL (Polynomial.C a + Polynomial.X * b.map Polynomial.C) = 0 := by
      have hdiff : phiL (f - (Polynomial.C a + Polynomial.X * b.map Polynomial.C)) = 0 := by
        rw [Ideal.mem_span_singleton] at hab
        rcases hab with ⟨q, hq⟩
        rw [hq, map_mul, phiL_polyQ4, zero_mul]
      rw [map_sub, hf, zero_sub, neg_eq_zero] at hdiff
      exact hdiff
    have hb0 : b = 0 := by
      by_contra hbne
      let d := b.natDegree
      have hmul : (algebraMap R3 L3 x3) ^ (d + 1) *
          phiL (Polynomial.C a + Polynomial.X * b.map Polynomial.C) = 0 := by
        rw [hphi_ab, mul_zero]
      have hsum : phiL (Polynomial.X * b.map Polynomial.C) =
          ∑ k ∈ Finset.range (d + 1),
            algebraMap R3 L3 (Polynomial.C (b.coeff k)) *
              (-(algebraMap R3 L3 (z3 ^ 2 + w3 ^ 3)) *
                IsLocalization.Away.invSelf x3) ^ (k + 1) := by
        rw [map_mul]
        have hbm : b.map Polynomial.C = ∑ k ∈ Finset.range (d + 1),
            Polynomial.C (Polynomial.C (b.coeff k)) * Polynomial.X ^ k := by
          rw [Polynomial.as_sum_range' (b.map Polynomial.C) (d + 1)
            (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Polynomial.coeff_map, Polynomial.C_mul_X_pow_eq_monomial]
        rw [hbm, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [phiL, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
          Polynomial.eval₂_C, Polynomial.eval₂_X]
        ring
      have hclear : algebraMap R3 L3
          (x3 ^ (d + 1) * a + ∑ k ∈ Finset.range (d + 1),
            Polynomial.C (b.coeff k) * (-(z3 ^ 2 + w3 ^ 3)) ^ (k + 1) * x3 ^ (d - k)) = 0 := by
        rw [map_add, map_mul, map_pow, map_sum]
        have hterm : ∀ k ∈ Finset.range (d + 1),
            algebraMap R3 L3
              (Polynomial.C (b.coeff k) * (-(z3 ^ 2 + w3 ^ 3)) ^ (k + 1) * x3 ^ (d - k)) =
            (algebraMap R3 L3 x3) ^ (d + 1) *
              (algebraMap R3 L3 (Polynomial.C (b.coeff k)) *
                (-(algebraMap R3 L3 (z3 ^ 2 + w3 ^ 3)) *
                  IsLocalization.Away.invSelf x3) ^ (k + 1)) := by
          intro k hk
          have hklt : k < d + 1 := Finset.mem_range.mp hk
          have hexp : d + 1 = (d - k) + (k + 1) := by omega
          rw [map_mul, map_mul, map_pow, map_pow, map_neg]
          calc algebraMap R3 L3 (Polynomial.C (b.coeff k)) *
                (-algebraMap R3 L3 (z3 ^ 2 + w3 ^ 3)) ^ (k + 1) *
                algebraMap R3 L3 x3 ^ (d - k)
              = algebraMap R3 L3 x3 ^ (d - k) *
                (algebraMap R3 L3 x3 * IsLocalization.Away.invSelf x3) ^ (k + 1) *
                algebraMap R3 L3 (Polynomial.C (b.coeff k)) *
                (-algebraMap R3 L3 (z3 ^ 2 + w3 ^ 3)) ^ (k + 1) := by
                  rw [IsLocalization.Away.mul_invSelf, one_pow, mul_one]; ring
            _ = algebraMap R3 L3 x3 ^ ((d - k) + (k + 1)) *
                (algebraMap R3 L3 (Polynomial.C (b.coeff k)) *
                  ((-algebraMap R3 L3 (z3 ^ 2 + w3 ^ 3)) *
                    IsLocalization.Away.invSelf x3) ^ (k + 1)) := by
                  rw [pow_add, mul_pow, mul_pow]; ring
            _ = (algebraMap R3 L3 x3) ^ (d + 1) *
                (algebraMap R3 L3 (Polynomial.C (b.coeff k)) *
                  (-(algebraMap R3 L3 (z3 ^ 2 + w3 ^ 3)) *
                    IsLocalization.Away.invSelf x3) ^ (k + 1)) := by rw [← hexp]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hsum, ← mul_add]
        simpa [phiL] using hmul
      have hinj : Function.Injective (algebraMap R3 L3) :=
        IsLocalization.injective L3 powers_x3_le_nzd
      have hzero : x3 ^ (d + 1) * a + ∑ k ∈ Finset.range (d + 1),
          Polynomial.C (b.coeff k) * (-(z3 ^ 2 + w3 ^ 3)) ^ (k + 1) * x3 ^ (d - k) = 0 :=
        hinj (by rw [hclear, map_zero])
      have heval0 := congrArg (Polynomial.evalRingHom (0 : R2)) hzero
      simp only [map_add, map_mul, map_pow, map_sum, map_neg, Polynomial.coe_evalRingHom,
        Polynomial.eval_X, Polynomial.eval_C, x3, z3, w3] at heval0
      rw [Polynomial.eval_zero, zero_pow (Nat.succ_ne_zero d), zero_mul, zero_add] at heval0
      rw [Finset.sum_range_succ] at heval0
      have hprev : ∑ k ∈ Finset.range d,
          b.coeff k * (-(z2 ^ 2 + w2 ^ 3)) ^ (k + 1) * (0 : R2) ^ (d - k) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hklt : k < d := Finset.mem_range.mp hk
        rw [zero_pow (by omega), mul_zero]
      rw [hprev, zero_add, Nat.sub_self, pow_zero, mul_one] at heval0
      have hlead : b.coeff d ≠ 0 := by
        exact Polynomial.leadingCoeff_ne_zero.mpr hbne
      have hpow_ne : (-(z2 ^ 2 + w2 ^ 3)) ^ (d + 1) ≠ 0 :=
        pow_ne_zero _ (neg_ne_zero.mpr z2_sq_add_w2_cube_ne_zero)
      exact mul_ne_zero hlead hpow_ne heval0
    have ha0 : a = 0 := by
      rw [hb0, Polynomial.map_zero, mul_zero, add_zero] at hphi_ab
      have hinj : Function.Injective (algebraMap R3 L3) :=
        IsLocalization.injective L3 powers_x3_le_nzd
      exact hinj (by simpa [phiL] using hphi_ab)
    rw [hb0, ha0, map_zero, Polynomial.map_zero, mul_zero, add_zero, sub_zero] at hab
    exact hab
  · intro f hf
    rw [Ideal.mem_span_singleton] at hf
    rcases hf with ⟨q, rfl⟩
    rw [RingHom.mem_ker, map_mul, phiL_polyQ4, zero_mul]

private abbrev RingB := B4 ⧸ Ideal.span ({polyQ4} : Set B4)

private noncomputable def phiB : RingB →+* L3 :=
  Ideal.Quotient.lift (Ideal.span ({polyQ4} : Set B4)) phiL (fun f hf => by
    rw [← ker_phiL] at hf
    exact hf)

private lemma phiB_injective : Function.Injective phiB := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  change phiL f = 0 at hq
  rw [← RingHom.mem_ker, ker_phiL] at hq
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hq

private lemma isDomain_RingB : IsDomain RingB := by
  have : IsDomain L3 := isDomain_L3
  exact Function.Injective.isDomain phiB phiB_injective

private lemma isPrime_polyQ4_ideal : (Ideal.span ({polyQ4} : Set B4)).IsPrime := by
  have : IsDomain RingB := isDomain_RingB
  exact (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance

private lemma isDomain_coordRing : IsDomain coordRing := by
  have : IsDomain RingB := isDomain_RingB
  exact coordRingEquivB.toMulEquiv.isDomain RingB

private lemma irreducible_brieskornPoly : Irreducible brieskornPoly := by
  have : IsDomain coordRing := isDomain_coordRing
  have hprime_ideal : (Ideal.span ({brieskornPoly} : Set R4)).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  have hne : brieskornPoly ≠ 0 := by
    intro h
    have hev := congrArg (MvPolynomial.eval (![1, 0, 0, 0] : Fin 4 → ℂ)) h
    simp [brieskornPoly] at hev
  have hprime : Prime brieskornPoly := (Ideal.span_singleton_prime hne).mp hprime_ideal
  exact hprime.irreducible

private noncomputable def xB : RingB :=
  Ideal.Quotient.mk (Ideal.span ({polyQ4} : Set B4)) (Polynomial.C x3)

private lemma xB_ne_zero : xB ≠ 0 := by
  intro h
  have h1 : phiB xB = 0 := by rw [h, map_zero]
  have h2 : phiB xB = algebraMap R3 L3 x3 := by simp [phiB, xB, phiL]
  rw [h2] at h1
  have hinj : Function.Injective (algebraMap R3 L3) :=
    IsLocalization.injective L3 powers_x3_le_nzd
  exact x3_ne_zero (hinj (by rw [h1, map_zero]))

private noncomputable def psiInner : R2 →+* Polynomial ℂ :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 2))
    (Polynomial.C Complex.I * Polynomial.X ^ 3)

private lemma psiInner_cusp : psiInner (z2 ^ 2 + w2 ^ 3) = 0 := by
  simp only [psiInner, z2, w2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
  have hI : (Polynomial.C Complex.I : Polynomial ℂ) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  calc (Polynomial.C Complex.I * Polynomial.X ^ 3) ^ 2 + (Polynomial.X ^ 2) ^ 3
      = (Polynomial.C Complex.I) ^ 2 * Polynomial.X ^ 6 + Polynomial.X ^ 6 := by ring
    _ = 0 := by rw [hI]; ring

private lemma eval_X_sq_coeff_even (p : Polynomial ℂ) (k : ℕ) :
    (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 2) p).coeff (2 * k) = p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, ← pow_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    split_ifs with h1 h2
    · ring
    · omega
    · omega
    · ring

private lemma eval_X_sq_coeff_odd (p : Polynomial ℂ) (k : ℕ) :
    (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 2) p).coeff (2 * k + 1) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq, add_zero]
  | monomial n a =>
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, ← pow_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hne : 2 * k + 1 ≠ 2 * n := by omega
    simp [hne]

private lemma ker_psiInner : RingHom.ker psiInner = Ideal.span ({z2 ^ 2 + w2 ^ 3} : Set R2) := by
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker] at hf
    have hdeg_lt : (w2 ^ 3 : R2).degree < (z2 ^ 2 : R2).degree := by
      have hw3 : (w2 ^ 3 : R2) = Polynomial.C (Polynomial.X ^ 3) := by rw [w2, map_pow]
      rw [hw3, z2, Polynomial.degree_X_pow]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    have hmonic : (z2 ^ 2 + w2 ^ 3 : R2).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_add_of_degree_lt' hdeg_lt]
      simp [z2]
    let r := f %ₘ (z2 ^ 2 + w2 ^ 3)
    have hdiv : f = (z2 ^ 2 + w2 ^ 3) * (f /ₘ (z2 ^ 2 + w2 ^ 3)) + r :=
      (Polynomial.modByMonic_add_div f (z2 ^ 2 + w2 ^ 3)).symm.trans (add_comm _ _)
    have hr_deg : r.degree < (z2 ^ 2 + w2 ^ 3 : R2).degree :=
      Polynomial.degree_modByMonic_lt f hmonic
    have hdeg2 : (z2 ^ 2 + w2 ^ 3 : R2).degree = 2 := by
      rw [Polynomial.degree_add_eq_left_of_degree_lt hdeg_lt, z2, Polynomial.degree_X_pow]
      rfl
    rw [hdeg2] at hr_deg
    have hr_form : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
      ext n
      match n with
      | 0 => simp
      | 1 => simp
      | n + 2 =>
        have hlt : r.degree < (n + 2 : ℕ) :=
          lt_of_lt_of_le hr_deg (by exact_mod_cast (by omega : 2 ≤ n + 2))
        simp [Polynomial.coeff_eq_zero_of_degree_lt hlt, Polynomial.coeff_C_mul_X]
    have hpsi_r : psiInner r = 0 := by
      have := congrArg psiInner hdiv
      rw [hf, map_add, map_mul, psiInner_cusp, zero_mul, zero_add] at this
      exact this.symm
    rw [hr_form, map_add, map_mul] at hpsi_r
    simp only [psiInner, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X] at hpsi_r
    have hr1 : r.coeff 1 = 0 := by
      ext k
      have hc := congrArg (fun p : Polynomial ℂ => p.coeff (2 * k + 3)) hpsi_r
      simp only [Polynomial.coeff_add, Polynomial.coeff_zero] at hc
      have hev : (Polynomial.eval₂ Polynomial.C (Polynomial.X ^ 2) (r.coeff 0)).coeff
          (2 * (k + 1) + 1) = 0 := by
        simpa [Polynomial.coe_eval₂RingHom] using eval_X_sq_coeff_odd (r.coeff 0) (k + 1)
      have hidx : 2 * k + 3 = 2 * (k + 1) + 1 := by ring
      rw [hidx, hev, zero_add] at hc
      have hmul : (Polynomial.eval₂ Polynomial.C (Polynomial.X ^ 2) (r.coeff 1) *
          (Polynomial.C Complex.I * Polynomial.X ^ 3)).coeff (2 * (k + 1) + 1) =
          Complex.I * (r.coeff 1).coeff k := by
        have hre : Polynomial.eval₂ Polynomial.C (Polynomial.X ^ 2) (r.coeff 1) *
            (Polynomial.C Complex.I * Polynomial.X ^ 3) =
            Polynomial.C Complex.I *
              (Polynomial.eval₂ Polynomial.C (Polynomial.X ^ 2) (r.coeff 1) *
                Polynomial.X ^ 3) := by ring
        rw [hre, Polynomial.coeff_C_mul]
        have hidx2 : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
        rw [hidx2, Polynomial.coeff_mul_X_pow]
        have hev2 := eval_X_sq_coeff_even (r.coeff 1) k
        simpa [Polynomial.coe_eval₂RingHom] using congrArg (Complex.I * ·) hev2
      rw [hmul] at hc
      exact (mul_eq_zero.mp hc).resolve_left Complex.I_ne_zero
    have hr0 : r.coeff 0 = 0 := by
      rw [hr1, Polynomial.eval₂_zero, zero_mul, add_zero] at hpsi_r
      ext k
      have hc := congrArg (fun p : Polynomial ℂ => p.coeff (2 * k)) hpsi_r
      have hev := eval_X_sq_coeff_even (r.coeff 0) k
      rw [Polynomial.coe_eval₂RingHom] at hev
      rw [hev, Polynomial.coeff_zero] at hc
      exact hc
    have hr_zero : r = 0 := by rw [hr_form, hr0, hr1]; simp
    rw [hr_zero, add_zero] at hdiv
    rw [Ideal.mem_span_singleton]
    exact ⟨f /ₘ (z2 ^ 2 + w2 ^ 3), hdiv⟩
  · intro f hf
    rw [Ideal.mem_span_singleton] at hf
    rcases hf with ⟨q, rfl⟩
    rw [RingHom.mem_ker, map_mul, psiInner_cusp, zero_mul]

private noncomputable def psiX : B4 →+* Polynomial (Polynomial ℂ) :=
  Polynomial.eval₂RingHom
    (Polynomial.C.comp (psiInner.comp (Polynomial.evalRingHom (0 : R2))))
    Polynomial.X

private lemma prime_xB : Prime xB := by
  have : IsDomain RingB := isDomain_RingB
  rw [← Ideal.span_singleton_prime xB_ne_zero]
  have hker_eq : RingHom.ker (Ideal.Quotient.lift (Ideal.span ({polyQ4} : Set B4)) psiX (fun f hf => by
      rw [Ideal.mem_span_singleton] at hf
      rcases hf with ⟨q, rfl⟩
      rw [map_mul]
      have hq4 : psiX polyQ4 = 0 := by
        simp only [psiX, polyQ4, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add,
          Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, RingHom.comp_apply,
          Polynomial.coe_evalRingHom, x3, z3, w3, Polynomial.eval_X, map_zero, zero_mul, zero_add]
        rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_C,
          Polynomial.eval_C, psiInner_cusp, map_zero]
      rw [hq4, zero_mul])) = Ideal.span ({xB} : Set RingB) := by
    apply le_antisymm
    · intro q hq
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [RingHom.mem_ker] at hq
      change psiX f = 0 at hq
      have hdecomp : ∀ k : ℕ, ∃ (g : R3) (h : R2),
          f.coeff k = x3 * g + Polynomial.C h ∧ h ∈ Ideal.span ({z2 ^ 2 + w2 ^ 3} : Set R2) := by
        intro k
        refine ⟨(f.coeff k).divX, (f.coeff k).coeff 0,
          (Polynomial.X_mul_divX_add (f.coeff k)).symm, ?_⟩
        rw [← ker_psiInner, RingHom.mem_ker]
        have hc := congrArg (fun p : Polynomial (Polynomial ℂ) => p.coeff k) hq
        have hpsic : (psiX f).coeff k = psiInner ((f.coeff k).coeff 0) := by
          have : psiX f = f.map (psiInner.comp (Polynomial.evalRingHom (0 : R2))) := rfl
          rw [this, Polynomial.coeff_map, RingHom.comp_apply, Polynomial.coe_evalRingHom,
            ← Polynomial.coeff_zero_eq_eval_zero]
        rwa [hpsic, Polynomial.coeff_zero] at hc
      have hmem_span : ∀ k : ℕ, Polynomial.C (f.coeff k) * Polynomial.X ^ k ∈
          Ideal.span ({polyQ4, Polynomial.C x3} : Set B4) := by
        intro k
        obtain ⟨g, h, hfg, hh⟩ := hdecomp k
        rw [Ideal.mem_span_singleton] at hh
        rcases hh with ⟨u, rfl⟩
        rw [hfg, map_add, map_mul, add_mul]
        apply Ideal.add_mem
        · have : Polynomial.C x3 * Polynomial.C g * Polynomial.X ^ k =
              (Polynomial.C g * Polynomial.X ^ k) * Polynomial.C x3 := by ring
          rw [this]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
        · have hC : Polynomial.C (Polynomial.C ((z2 ^ 2 + w2 ^ 3) * u)) =
              Polynomial.C (z3 ^ 2 + w3 ^ 3) * Polynomial.C (Polynomial.C u) := by
            simp [z3, w3]
          have hrel : Polynomial.C (z3 ^ 2 + w3 ^ 3) = polyQ4 - Polynomial.C x3 * Polynomial.X := by
            simp [polyQ4]
          rw [hC, hrel]
          have hsub : (polyQ4 - Polynomial.C x3 * Polynomial.X) * Polynomial.C (Polynomial.C u) *
                Polynomial.X ^ k =
              (Polynomial.C (Polynomial.C u) * Polynomial.X ^ k) * polyQ4 -
              (Polynomial.X * Polynomial.C (Polynomial.C u) * Polynomial.X ^ k) * Polynomial.C x3 := by
            ring
          rw [hsub]
          exact Ideal.sub_mem _
            (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
            (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      have hf_mem : f ∈ Ideal.span ({polyQ4, Polynomial.C x3} : Set B4) := by
        rw [Polynomial.as_sum_range f]
        apply Ideal.sum_mem
        intro k _
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        exact hmem_span k
      rw [Ideal.mem_span_pair] at hf_mem
      rcases hf_mem with ⟨a, b, hab⟩
      rw [Ideal.mem_span_singleton]
      refine ⟨Ideal.Quotient.mk _ b, ?_⟩
      rw [← hab, map_add, map_mul, map_mul]
      have hq0 : Ideal.Quotient.mk (Ideal.span ({polyQ4} : Set B4)) polyQ4 = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton polyQ4))
      rw [hq0, mul_zero, zero_add, mul_comm]
      rfl
    · intro q hq
      rw [Ideal.mem_span_singleton] at hq
      rcases hq with ⟨r, rfl⟩
      rw [RingHom.mem_ker, map_mul]
      have hx0 : ∀ H, Ideal.Quotient.lift (Ideal.span ({polyQ4} : Set B4)) psiX H xB = 0 := by
        intro H
        change psiX (Polynomial.C x3) = 0
        simp [psiX, x3]
      rw [hx0, zero_mul]
  rw [← hker_eq]
  exact RingHom.ker_isPrime _

private lemma isIntegrallyClosed_RingB : IsIntegrallyClosed RingB := by
  have : IsDomain RingB := isDomain_RingB
  have : IsDomain L3 := isDomain_L3
  have : IsIntegrallyClosed L3 := isIntegrallyClosed_L3
  let _ : Algebra RingB L3 := phiB.toAlgebra
  have hloc : IsLocalization (Submonoid.powers xB) L3 := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, n, rfl⟩
      change IsUnit (phiB (xB ^ n))
      rw [map_pow]
      have hxB_eq : phiB xB = algebraMap R3 L3 x3 := by simp [phiB, xB, phiL]
      rw [hxB_eq]
      exact IsUnit.pow n (IsLocalization.Away.algebraMap_isUnit x3)
    · intro z
      obtain ⟨n, a, hza⟩ := IsLocalization.Away.surj x3 z
      refine ⟨⟨Ideal.Quotient.mk _ (Polynomial.C a), ⟨xB ^ n, n, rfl⟩⟩, ?_⟩
      change z * phiB (xB ^ n) = phiB (Ideal.Quotient.mk _ (Polynomial.C a))
      rw [map_pow]
      simpa [phiB, xB, phiL] using hza
    · intro a b hab
      have hsub : phiB a = phiB b := hab
      exact ⟨1, by rw [phiB_injective hsub]⟩
  let K := FractionRing RingB
  have hpow_le : Submonoid.powers xB ≤ nonZeroDivisors RingB := by
    rintro _ ⟨n, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact pow_ne_zero n xB_ne_zero
  let gL : L3 →+* K :=
    IsLocalization.lift (M := Submonoid.powers xB) (g := algebraMap RingB K) (fun ⟨y, hy⟩ =>
      IsLocalization.map_units K ⟨y, hpow_le hy⟩)
  let _ : Algebra L3 K := gL.toAlgebra
  have : IsScalarTower RingB L3 K := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap RingB K r = gL (phiB r)
    exact (IsLocalization.lift_eq (M := Submonoid.powers xB)
      (g := algebraMap RingB K) _ r).symm
  have : IsFractionRing L3 K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers xB) L3 K
  refine (isIntegrallyClosed_iff K).mpr ?_
  intro α hα
  have hαL : IsIntegral L3 α := hα.tower_top
  obtain ⟨z, hz⟩ := (isIntegrallyClosed_iff K).mp isIntegrallyClosed_L3 hαL
  obtain ⟨n, b, hzb⟩ := IsLocalization.Away.surj xB z
  have hfrac : α * algebraMap RingB K (xB ^ n) = algebraMap RingB K b := by
    rw [← hz, IsScalarTower.algebraMap_apply RingB L3 K b,
      IsScalarTower.algebraMap_apply RingB L3 K (xB ^ n), ← map_mul, map_pow, hzb]
  clear hz hzb z hαL
  induction n using Nat.strong_induction_on generalizing b with
  | h n ih =>
    cases n with
    | zero =>
      refine ⟨b, ?_⟩
      simpa using hfrac.symm
    | succ m =>
      obtain ⟨P, hPmonic, hPeval⟩ := hα
      set d := P.natDegree
      have hd_pos : 0 < d := by
        by_contra hd0
        have hd : d = 0 := Nat.eq_zero_of_not_pos hd0
        have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hPmonic hd
        rw [hP1, Polynomial.eval₂_one] at hPeval
        exact one_ne_zero hPeval
      have heval_sum : α ^ d + ∑ i ∈ Finset.range d,
          algebraMap RingB K (P.coeff i) * α ^ i = 0 := by
        rw [← hPeval, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, add_comm]
        congr 1
        rw [show P.coeff d = 1 from hPmonic.leadingCoeff, map_one, one_mul]
      have hmul := congrArg (fun t : K => t * (algebraMap RingB K (xB ^ (m + 1))) ^ d) heval_sum
      simp only [zero_mul, add_mul] at hmul
      rw [Finset.sum_mul] at hmul
      have hterm1 : α ^ d * (algebraMap RingB K (xB ^ (m + 1))) ^ d =
          algebraMap RingB K (b ^ d) := by
        rw [← mul_pow, hfrac, map_pow]
      have hterm2 : ∀ i ∈ Finset.range d,
          algebraMap RingB K (P.coeff i) * α ^ i * (algebraMap RingB K (xB ^ (m + 1))) ^ d =
          algebraMap RingB K (P.coeff i * b ^ i * (xB ^ (m + 1)) ^ (d - i)) := by
        intro i hi
        have hilt : i < d := Finset.mem_range.mp hi
        have hexp : d = i + (d - i) := by omega
        rw [map_mul, map_mul, map_pow (algebraMap RingB K) b i,
          map_pow (algebraMap RingB K) (xB ^ (m + 1)) (d - i)]
        calc algebraMap RingB K (P.coeff i) * α ^ i *
              (algebraMap RingB K (xB ^ (m + 1))) ^ d
            = algebraMap RingB K (P.coeff i) * α ^ i *
              ((algebraMap RingB K (xB ^ (m + 1))) ^ i *
                (algebraMap RingB K (xB ^ (m + 1))) ^ (d - i)) := by rw [← pow_add, ← hexp]
          _ = algebraMap RingB K (P.coeff i) * (α * algebraMap RingB K (xB ^ (m + 1))) ^ i *
              (algebraMap RingB K (xB ^ (m + 1))) ^ (d - i) := by rw [mul_pow]; ring
          _ = algebraMap RingB K (P.coeff i) * algebraMap RingB K b ^ i *
              (algebraMap RingB K (xB ^ (m + 1))) ^ (d - i) := by rw [hfrac]
      rw [hterm1, Finset.sum_congr rfl hterm2, ← map_sum, ← map_add] at hmul
      have hB0 : b ^ d + ∑ i ∈ Finset.range d,
          P.coeff i * b ^ i * (xB ^ (m + 1)) ^ (d - i) = 0 :=
        IsFractionRing.injective RingB K (by rw [hmul, map_zero])
      have hdvd_sum : xB ∣ ∑ i ∈ Finset.range d,
          P.coeff i * b ^ i * (xB ^ (m + 1)) ^ (d - i) := by
        apply Finset.dvd_sum
        intro i hi
        have hilt : i < d := Finset.mem_range.mp hi
        apply dvd_mul_of_dvd_right
        apply dvd_pow _ (by omega)
        exact dvd_pow_self xB (Nat.succ_ne_zero m)
      have hdvd_bd : xB ∣ b ^ d := by
        have hbeq : b ^ d = -(∑ i ∈ Finset.range d,
            P.coeff i * b ^ i * (xB ^ (m + 1)) ^ (d - i)) := eq_neg_of_add_eq_zero_left hB0
        rw [hbeq]
        exact dvd_neg.mpr hdvd_sum
      have hdvd_b : xB ∣ b := prime_xB.dvd_of_dvd_pow hdvd_bd
      rcases hdvd_b with ⟨b', rfl⟩
      have hfrac' : α * algebraMap RingB K (xB ^ m) = algebraMap RingB K b' := by
        have hxK : algebraMap RingB K xB ≠ 0 := by
          intro h0
          exact xB_ne_zero (IsFractionRing.injective RingB K (by rw [h0, map_zero]))
        apply mul_right_cancel₀ hxK
        calc α * algebraMap RingB K (xB ^ m) * algebraMap RingB K xB
            = α * algebraMap RingB K (xB ^ (m + 1)) := by rw [pow_succ, map_mul, mul_assoc]
          _ = algebraMap RingB K (xB * b') := hfrac
          _ = algebraMap RingB K b' * algebraMap RingB K xB := by rw [map_mul, mul_comm]
      exact ih m (Nat.lt_succ_self m) b' hfrac'

private lemma isIntegrallyClosed_coordRing : IsIntegrallyClosed coordRing := by
  have : IsIntegrallyClosed RingB := isIntegrallyClosed_RingB
  exact IsIntegrallyClosed.of_equiv coordRingEquivB.symm

private lemma isIntegrallyClosed_localizations :
    ∀ (p : Ideal coordRing) [p.IsPrime], IsIntegrallyClosed (Localization.AtPrime p) := by
  intro p hp
  have : IsDomain coordRing := isDomain_coordRing
  have : IsIntegrallyClosed coordRing := isIntegrallyClosed_coordRing
  exact isIntegrallyClosed_of_isLocalization (Localization.AtPrime p) p.primeCompl
    p.primeCompl_le_nonZeroDivisors

end Normality

/-!
## Part 2: Singularity at the Origin (Jacobian, Zariski Cotangent Space, Analytic Non-Smoothness)
-/

section Singularity

private lemma pderiv_brieskornPoly (i : Fin 4) :
    MvPolynomial.pderiv i brieskornPoly =
      match i with
      | ⟨0, _⟩ => 2 * MvPolynomial.X 0
      | ⟨1, _⟩ => 2 * MvPolynomial.X 1
      | ⟨2, _⟩ => 2 * MvPolynomial.X 2
      | ⟨3, _⟩ => 3 * MvPolynomial.X 3 ^ 2 := by
  fin_cases i <;> simp [brieskornPoly]

private lemma jacobian_iff_zero :
    ∀ p : Fin 4 → ℂ, p ∈ varietySet →
      ((∀ i : Fin 4, MvPolynomial.eval p (MvPolynomial.pderiv i brieskornPoly) = 0) ↔ p = 0) := by
  intro p _
  constructor
  · intro h
    ext i
    have hi := h i
    fin_cases i
    · rw [pderiv_brieskornPoly] at hi; simp at hi; exact hi
    · rw [pderiv_brieskornPoly] at hi; simp at hi; exact hi
    · rw [pderiv_brieskornPoly] at hi; simp at hi; exact hi
    · rw [pderiv_brieskornPoly] at hi; simp at hi; exact hi
  · rintro rfl i
    fin_cases i <;> rw [pderiv_brieskornPoly] <;> simp

private lemma mk_X_mem_originIdeal (i : Fin 4) :
    Ideal.Quotient.mk (Ideal.span ({brieskornPoly} : Set R4)) (MvPolynomial.X i) ∈ originIdeal := by
  rw [originIdeal, RingHom.mem_ker]
  change MvPolynomial.eval (0 : Fin 4 → ℂ) (MvPolynomial.X i) = 0
  simp

private lemma eval_zero_pderiv_mul_zero {a b : R4}
    (ha : MvPolynomial.eval (0 : Fin 4 → ℂ) a = 0)
    (hb : MvPolynomial.eval (0 : Fin 4 → ℂ) b = 0) (j : Fin 4) :
    MvPolynomial.eval (0 : Fin 4 → ℂ) (MvPolynomial.pderiv j (a * b)) = 0 := by
  rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, ha, hb]
  ring

private lemma finrank_cotangent_eq_four :
    Module.finrank ℂ originIdeal.Cotangent = 4 := by
  let mkQ : R4 →+* coordRing := Ideal.Quotient.mk (Ideal.span ({brieskornPoly} : Set R4))
  let v : Fin 4 → originIdeal.Cotangent := fun i =>
    originIdeal.toCotangent ⟨mkQ (MvPolynomial.X i), mk_X_mem_originIdeal i⟩
  let e : (Fin 4 → ℂ) →ₗ[ℂ] originIdeal.Cotangent :=
    Fintype.linearCombination ℂ v
  have hcot_smul : ∀ (a : ℂ) (x : originIdeal),
      originIdeal.toCotangent (a • x) = a • originIdeal.toCotangent x := by
    intro a x
    rw [← algebraMap_smul coordRing a x, map_smul,
      IsScalarTower.algebraMap_smul coordRing a (originIdeal.toCotangent x)]
  have he_formula : ∀ c : Fin 4 → ℂ, e c = originIdeal.toCotangent
      ⟨mkQ (∑ i : Fin 4, MvPolynomial.C (c i) * MvPolynomial.X i), by
        rw [originIdeal, RingHom.mem_ker]
        change MvPolynomial.eval (0 : Fin 4 → ℂ)
          (∑ i : Fin 4, MvPolynomial.C (c i) * MvPolynomial.X i) = 0
        simp⟩ := by
    intro c
    have hsum_el : (∑ i : Fin 4, c i • (⟨mkQ (MvPolynomial.X i), mk_X_mem_originIdeal i⟩ :
          originIdeal)) =
        ⟨mkQ (∑ i : Fin 4, MvPolynomial.C (c i) * MvPolynomial.X i), by
          rw [originIdeal, RingHom.mem_ker]
          change MvPolynomial.eval (0 : Fin 4 → ℂ)
            (∑ i : Fin 4, MvPolynomial.C (c i) * MvPolynomial.X i) = 0
          simp⟩ := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, map_sum, map_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      change c i • mkQ (MvPolynomial.X i) = mkQ (MvPolynomial.C (c i)) * mkQ (MvPolynomial.X i)
      exact Algebra.smul_def (c i) (mkQ (MvPolynomial.X i))
    calc e c = ∑ i : Fin 4, c i • originIdeal.toCotangent
            ⟨mkQ (MvPolynomial.X i), mk_X_mem_originIdeal i⟩ := rfl
      _ = originIdeal.toCotangent (∑ i : Fin 4, c i •
            (⟨mkQ (MvPolynomial.X i), mk_X_mem_originIdeal i⟩ : originIdeal)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => (hcot_smul (c i) _).symm
      _ = _ := congrArg originIdeal.toCotangent hsum_el
  have hsurj : Function.Surjective e := by
    intro y
    obtain ⟨⟨q, hq⟩, rfl⟩ := originIdeal.toCotangent_surjective y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hf0 : MvPolynomial.eval (0 : Fin 4 → ℂ) f = 0 := hq
    let c : Fin 4 → ℂ := fun i => MvPolynomial.eval (0 : Fin 4 → ℂ) (MvPolynomial.pderiv i f)
    refine ⟨c, ?_⟩
    rw [he_formula c, originIdeal.toCotangent_eq]
    change mkQ (∑ i : Fin 4, MvPolynomial.C (c i) * MvPolynomial.X i) - mkQ f ∈ originIdeal ^ 2
    rw [← map_sub]
    let r : R4 := (∑ i : Fin 4, MvPolynomial.C (c i) * MvPolynomial.X i) - f
    change mkQ r ∈ originIdeal ^ 2
    have hr0 : MvPolynomial.eval (0 : Fin 4 → ℂ) r = 0 := by
      rw [show r = (∑ i : Fin 4, MvPolynomial.C (c i) * MvPolynomial.X i) - f from rfl,
        map_sub, hf0, sub_zero]
      simp
    have hr1 : ∀ j : Fin 4, MvPolynomial.eval (0 : Fin 4 → ℂ) (MvPolynomial.pderiv j r) = 0 := by
      intro j
      simp only [r, c, map_sub, map_sum, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
        zero_mul, zero_add]
      have hsum : ∑ i : Fin 4, MvPolynomial.eval (0 : Fin 4 → ℂ)
          (MvPolynomial.C (MvPolynomial.eval 0 (MvPolynomial.pderiv i f)) *
            MvPolynomial.pderiv j (MvPolynomial.X i)) =
          MvPolynomial.eval (0 : Fin 4 → ℂ) (MvPolynomial.pderiv j f) := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          simp [MvPolynomial.pderiv_X_of_ne hij]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      rw [hsum, sub_self]
    have hmon : ∀ d : Fin 4 →₀ ℕ, r.coeff d ≠ 0 → 2 ≤ ∑ i : Fin 4, d i := by
      intro d hd
      by_contra hlt
      push Not at hlt
      have hle : ∑ i : Fin 4, d i ≤ 1 := Nat.lt_succ_iff.mp hlt
      by_cases hsum0 : ∑ i : Fin 4, d i = 0
      · have hd0 : d = 0 := by
          ext i
          exact Finset.sum_eq_zero_iff.mp hsum0 i (Finset.mem_univ i)
        subst hd0
        have heval0 : MvPolynomial.eval (0 : Fin 4 → ℂ) r = r.coeff 0 := by
          rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
        rw [heval0] at hr0
        exact hd hr0
      · have hsum1 : ∑ i : Fin 4, d i = 1 := by omega
        have hex : ∃ j : Fin 4, d j = 1 ∧ ∀ i : Fin 4, i ≠ j → d i = 0 := by
          have hex1 : ∃ j ∈ (Finset.univ : Finset (Fin 4)), d j ≠ 0 := by
            by_contra hall
            push Not at hall
            have : ∑ i : Fin 4, d i = 0 := Finset.sum_eq_zero hall
            omega
          rcases hex1 with ⟨j, _, hjne⟩
          have hj1 : d j = 1 := by
            have hle_j : d j ≤ ∑ i : Fin 4, d i :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            omega
          refine ⟨j, hj1, fun i hij => ?_⟩
          have hpair : d i + d j ≤ ∑ k : Fin 4, d k := by
            have hsub : ({i, j} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
            have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => d k) hsub
              (fun _ _ _ => Nat.zero_le _)
            rw [Finset.sum_pair hij] at hsum_le
            exact hsum_le
          omega
        rcases hex with ⟨j, hj1, hjrest⟩
        have hdeq : d = Finsupp.single j 1 := by
          ext i
          by_cases hij : i = j
          · subst hij; simp [hj1]
          · simp [Finsupp.single_eq_of_ne hij, hjrest i hij]
        subst hdeq
        have hpj := hr1 j
        rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_pderiv] at hpj
        simp at hpj
        exact hd hpj
    rw [MvPolynomial.as_sum r, map_sum]
    apply Ideal.sum_mem
    intro d hd
    have hcoeff_ne : r.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hdeg2 : 2 ≤ ∑ i : Fin 4, d i := hmon d hcoeff_ne
    have hex1 : ∃ i : Fin 4, 1 ≤ d i := by
      by_contra hall
      push Not at hall
      have : ∑ i : Fin 4, d i = 0 :=
        Finset.sum_eq_zero fun i _ => Nat.lt_one_iff.mp (hall i)
      omega
    rcases hex1 with ⟨i, hi⟩
    let d' : Fin 4 →₀ ℕ := d - Finsupp.single i 1
    have hd_eq : d = d' + Finsupp.single i 1 := by
      ext k
      by_cases hki : k = i
      · subst hki; simp [d']; omega
      · simp [d', Finsupp.single_eq_of_ne hki]
    have hd'_ne : d' ≠ 0 := by
      intro hd'0
      rw [hd'0, zero_add] at hd_eq
      have : ∑ k : Fin 4, d k = 1 := by
        rw [hd_eq]
        simp
      omega
    have hmon_mul : MvPolynomial.monomial d (r.coeff d) =
        MvPolynomial.X i * MvPolynomial.monomial d' (r.coeff d) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, add_comm, ← hd_eq]
    rw [hmon_mul, map_mul, pow_two]
    apply Ideal.mul_mem_mul (mk_X_mem_originIdeal i)
    rw [originIdeal, RingHom.mem_ker]
    change MvPolynomial.eval (0 : Fin 4 → ℂ) (MvPolynomial.monomial d' (r.coeff d)) = 0
    rw [MvPolynomial.eval_monomial]
    have hex2 : ∃ k : Fin 4, d' k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hd'_ne (Finsupp.ext hall)
    rcases hex2 with ⟨k, hk⟩
    have hprod0 : (d'.prod fun n e => (0 : Fin 4 → ℂ) n ^ e) = 0 := by
      rw [Finsupp.prod]
      apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hk)
      exact zero_pow hk
    rw [hprod0, mul_zero]
  have hinj : Function.Injective e := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hlin : mkQ (∑ i : Fin 4, MvPolynomial.C (c i) * MvPolynomial.X i) ∈ originIdeal ^ 2 := by
      rw [he_formula c, originIdeal.toCotangent_eq_zero] at hc
      exact hc
    have hlift_sq : ∀ x ∈ originIdeal ^ 2,
        ∃ g : R4, mkQ g = x ∧ ∀ j : Fin 4, MvPolynomial.eval (0 : Fin 4 → ℂ)
          (MvPolynomial.pderiv j g) = 0 := by
      intro x hx
      rw [pow_two] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro m hm n hn
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective m
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective n
        exact ⟨a * b, map_mul mkQ a b, fun j => eval_zero_pderiv_mul_zero hm hn j⟩
      · rintro x₁ x₂ ⟨g₁, rfl, hg₁⟩ ⟨g₂, rfl, hg₂⟩
        exact ⟨g₁ + g₂, map_add mkQ g₁ g₂, fun j => by rw [map_add, map_add, hg₁ j, hg₂ j, add_zero]⟩
    obtain ⟨g, hgm, hg_der⟩ := hlift_sq _ hlin
    have hdiff : (∑ i : Fin 4, MvPolynomial.C (c i) * MvPolynomial.X i) - g ∈
        Ideal.span ({brieskornPoly} : Set R4) :=
      Ideal.Quotient.eq.mp hgm.symm
    rw [Ideal.mem_span_singleton] at hdiff
    rcases hdiff with ⟨h, hh⟩
    ext j
    have hder := congrArg (fun p : R4 => MvPolynomial.eval (0 : Fin 4 → ℂ)
      (MvPolynomial.pderiv j p)) hh
    simp only [map_sub, map_sum, hg_der j, sub_zero] at hder
    have hlhs : ∑ i : Fin 4, MvPolynomial.eval (0 : Fin 4 → ℂ)
        (MvPolynomial.pderiv j (MvPolynomial.C (c i) * MvPolynomial.X i)) = c j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [MvPolynomial.pderiv_X_of_ne hij]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    have hrhs : MvPolynomial.eval (0 : Fin 4 → ℂ)
        (MvPolynomial.pderiv j (brieskornPoly * h)) = 0 := by
      rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul]
      have hb0 : MvPolynomial.eval (0 : Fin 4 → ℂ) brieskornPoly = 0 := by simp [brieskornPoly]
      have hbd0 : MvPolynomial.eval (0 : Fin 4 → ℂ) (MvPolynomial.pderiv j brieskornPoly) = 0 :=
        (jacobian_iff_zero 0 (by simp [varietySet, brieskornPoly])).mpr rfl j
      rw [hb0, hbd0]
      ring
    rw [hlhs, hrhs] at hder
    exact hder
  have hequiv : (Fin 4 → ℂ) ≃ₗ[ℂ] originIdeal.Cotangent :=
    LinearEquiv.ofBijective e ⟨hinj, hsurj⟩
  rw [← hequiv.finrank_eq, Module.finrank_pi, Fintype.card_fin]

private lemma not_biholomorphic_at_origin :
    ∀ (d : ℕ) (U : Set (Fin d → ℂ)) (V : Set (Fin 4 → ℂ))
      (f : (Fin d → ℂ) → (Fin 4 → ℂ)) (g : (Fin 4 → ℂ) → (Fin d → ℂ)),
      U ∈ nhds (0 : Fin d → ℂ) → V ∈ nhds (0 : Fin 4 → ℂ) →
      f 0 = 0 → g 0 = 0 →
      DifferentiableAt ℂ f 0 → DifferentiableAt ℂ g 0 →
      (∀ u ∈ U, f u ∈ varietySet) →
      (∀ p ∈ V, p ∈ varietySet → f (g p) = p) → False := by
  intro d U V f g hU hV hf0 hg0 hf hg hfX hfg
  let Lf := fderiv ℂ f 0
  let Lg := fderiv ℂ g 0
  have hLf : HasFDerivAt f Lf 0 := hf.hasFDerivAt
  have hLg : HasFDerivAt g Lg 0 := hg.hasFDerivAt
  have hcomp : HasFDerivAt (f ∘ g) (Lf.comp Lg) 0 := by
    rw [← hg0] at hLf
    exact hLf.comp 0 hLg
  have hfix : ∀ w : Fin 4 → ℂ, (∀ t : ℂ, t • w ∈ varietySet) → Lf (Lg w) = w := by
    intro w hw
    have hline : HasDerivAt (fun t : ℂ => t • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const w
    have hcomp' : HasFDerivAt (f ∘ g) (Lf.comp Lg) ((0 : ℂ) • w) := by
      simpa using hcomp
    have hfg_line : HasDerivAt (fun t : ℂ => f (g (t • w))) (Lf (Lg w)) 0 := by
      simpa [Function.comp_def] using hcomp'.comp_hasDerivAt (0 : ℂ) hline
    have hev : (fun t : ℂ => f (g (t • w))) =ᶠ[𝓝 (0 : ℂ)] (fun t : ℂ => t • w) := by
      have hcont : Filter.Tendsto (fun t : ℂ => t • w) (𝓝 (0 : ℂ)) (𝓝 (0 : Fin 4 → ℂ)) := by
        have hc : Continuous (fun t : ℂ => t • w) := continuous_id.smul continuous_const
        simpa using hc.tendsto (0 : ℂ)
      filter_upwards [hcont.eventually hV] with t ht
      exact hfg (t • w) ht (hw t)
    have hfg_line2 : HasDerivAt (fun t : ℂ => f (g (t • w))) w 0 :=
      hline.congr_of_eventuallyEq hev
    exact hfg_line.unique hfg_line2
  let w₁ : Fin 4 → ℂ := fun i => if i = 0 then 1 else if i = 1 then Complex.I else 0
  let w₂ : Fin 4 → ℂ := fun i => if i = 0 then 1 else if i = 1 then -Complex.I else 0
  have hw₁ : ∀ t : ℂ, t • w₁ ∈ varietySet := by
    intro t
    simp only [varietySet, Set.mem_ofPred_eq, brieskornPoly, map_add, map_pow, MvPolynomial.eval_X,
      Pi.smul_apply, smul_eq_mul, w₁, ↓reduceIte, Fin.reduceEq]
    rw [mul_one, mul_zero, zero_pow two_ne_zero, zero_pow (by norm_num), add_zero, add_zero,
      mul_pow, Complex.I_sq]
    ring
  have hw₂ : ∀ t : ℂ, t • w₂ ∈ varietySet := by
    intro t
    simp only [varietySet, Set.mem_ofPred_eq, brieskornPoly, map_add, map_pow, MvPolynomial.eval_X,
      Pi.smul_apply, smul_eq_mul, w₂, ↓reduceIte, Fin.reduceEq]
    rw [mul_one, mul_zero, zero_pow two_ne_zero, zero_pow (by norm_num), add_zero, add_zero,
      mul_neg, neg_sq, mul_pow, Complex.I_sq]
    ring
  let v : Fin d → ℂ := Lg w₁ + Lg w₂
  have hLfv : Lf v = w₁ + w₂ := by
    simp only [v, map_add, hfix w₁ hw₁, hfix w₂ hw₂]
  have hderiv : HasDerivAt (fun t : ℂ => f (t • v)) (Lf v) 0 := by
    have hline : HasDerivAt (fun t : ℂ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
    have hLf' : HasFDerivAt f Lf ((0 : ℂ) • v) := by simpa using hLf
    simpa [Function.comp_def] using hLf'.comp_hasDerivAt (0 : ℂ) hline
  have hslope := hderiv.tendsto_slope_zero
  have hcoord : ∀ i : Fin 4,
      Filter.Tendsto (fun t : ℂ => f (t • v) i / t) (𝓝[≠] (0 : ℂ)) (𝓝 (Lf v i)) := by
    intro i
    have h1 := (continuous_apply i).tendsto (Lf v) |>.comp hslope
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    simp [hf0, div_eq_inv_mul]
  have hlim_f3 : Filter.Tendsto (fun t : ℂ => f (t • v) 3) (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    have hline_c : Continuous (fun t : ℂ => t • v) := continuous_id.smul continuous_const
    have hft : Filter.Tendsto (fun t : ℂ => f (t • v)) (𝓝 (0 : ℂ)) (𝓝 (0 : Fin 4 → ℂ)) := by
      have h1 : Filter.Tendsto (fun t : ℂ => t • v) (𝓝 (0 : ℂ)) (𝓝 (0 : Fin d → ℂ)) := by
        simpa using hline_c.tendsto (0 : ℂ)
      have h2 := hf.continuousAt.tendsto.comp h1
      simpa [Function.comp_def, hf0] using h2
    have h3 := ((continuous_apply (3 : Fin 4)).tendsto (0 : Fin 4 → ℂ)).comp hft
    exact h3.mono_left nhdsWithin_le_nhds
  have hlim_sum : Filter.Tendsto
      (fun t : ℂ => (f (t • v) 0 / t) ^ 2 + (f (t • v) 1 / t) ^ 2 +
        (f (t • v) 2 / t) ^ 2 + (f (t • v) 3 / t) ^ 2 * f (t • v) 3)
      (𝓝[≠] (0 : ℂ))
      (𝓝 ((Lf v 0) ^ 2 + (Lf v 1) ^ 2 + (Lf v 2) ^ 2 + (Lf v 3) ^ 2 * 0)) := by
    exact ((((hcoord 0).pow 2).add ((hcoord 1).pow 2)).add ((hcoord 2).pow 2)).add
      (((hcoord 3).pow 2).mul hlim_f3)
  have hlim4 : Filter.Tendsto
      (fun t : ℂ => (f (t • v) 0 / t) ^ 2 + (f (t • v) 1 / t) ^ 2 +
        (f (t • v) 2 / t) ^ 2 + (f (t • v) 3 / t) ^ 2 * f (t • v) 3)
      (𝓝[≠] (0 : ℂ)) (𝓝 (4 : ℂ)) := by
    convert hlim_sum using 2
    rw [hLfv]
    simp only [Pi.add_apply, w₁, w₂, ↓reduceIte, Fin.reduceEq]
    norm_num
  have hlim0 : Filter.Tendsto
      (fun t : ℂ => (f (t • v) 0 / t) ^ 2 + (f (t • v) 1 / t) ^ 2 +
        (f (t • v) 2 / t) ^ 2 + (f (t • v) 3 / t) ^ 2 * f (t • v) 3)
      (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    refine tendsto_const_nhds.congr' ?_
    have hline_c : Continuous (fun t : ℂ => t • v) := continuous_id.smul continuous_const
    have hcont : Filter.Tendsto (fun t : ℂ => t • v) (𝓝[≠] (0 : ℂ)) (𝓝 (0 : Fin d → ℂ)) :=
      (by simpa using hline_c.tendsto (0 : ℂ) :
        Filter.Tendsto (fun t : ℂ => t • v) (𝓝 (0 : ℂ)) (𝓝 (0 : Fin d → ℂ))).mono_left
        nhdsWithin_le_nhds
    filter_upwards [hcont.eventually hU, self_mem_nhdsWithin] with t htU (ht0 : t ≠ 0)
    have hX := hfX (t • v) htU
    simp only [varietySet, Set.mem_ofPred_eq, brieskornPoly, map_add, map_pow,
      MvPolynomial.eval_X] at hX
    have hdiv : (f (t • v) 0 / t) ^ 2 + (f (t • v) 1 / t) ^ 2 +
        (f (t • v) 2 / t) ^ 2 + (f (t • v) 3 / t) ^ 2 * f (t • v) 3 =
        (f (t • v) 0 ^ 2 + f (t • v) 1 ^ 2 + f (t • v) 2 ^ 2 + f (t • v) 3 ^ 3) / t ^ 2 := by
      field_simp [ht0]
    rw [hdiv, hX, zero_div]
  have h40 : (4 : ℂ) = 0 := tendsto_nhds_unique hlim4 hlim0
  norm_num at h40

end Singularity

/-!
## Part 3: Explicit Global Homeomorphism `Variety ≃ₜ (Fin 3 → ℂ)`

We construct an explicit continuous bijection `phiMap : Variety → (Fin 3 → ℂ)` with explicit
continuous inverse `psiMap : (Fin 3 → ℂ) → Variety` sending `origin` to `0`, using the
null-homotopy of the double rotation in `SO(3)` lifted to unit quaternions.
-/

section Homeomorphism

private abbrev C3 := Fin 3 → ℂ
private abbrev R3Vec := Fin 3 → ℝ

private def normSqC (z : C3) : ℝ :=
  Complex.normSq (z 0) + Complex.normSq (z 1) + Complex.normSq (z 2)

private noncomputable def radC (z : C3) : ℝ :=
  Real.sqrt (normSqC z)

private def dotC (z w : C3) : ℂ :=
  z 0 * w 0 + z 1 * w 1 + z 2 * w 2

private def reV (z : C3) : R3Vec := fun i => (z i).re
private def imV (z : C3) : R3Vec := fun i => (z i).im
private def conjV (z : C3) : C3 := fun i => starRingEnd ℂ (z i)
private def ofRealV (u : R3Vec) : C3 := fun i => (u i : ℂ)

private def crossR (u v : R3Vec) : R3Vec
  | ⟨0, _⟩ => u 1 * v 2 - u 2 * v 1
  | ⟨1, _⟩ => u 2 * v 0 - u 0 * v 2
  | ⟨2, _⟩ => u 0 * v 1 - u 1 * v 0

private def dotR (u v : R3Vec) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

private def normSqR (u : R3Vec) : ℝ :=
  dotR u u

private noncomputable def cbrtR (t : ℝ) : ℝ :=
  t ^ ((1 : ℝ) / 3)

private lemma cbrtR_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ cbrtR t :=
  Real.rpow_nonneg ht _

private lemma cbrtR_cube {t : ℝ} (ht : 0 ≤ t) : cbrtR t ^ 3 = t := by
  rw [cbrtR, ← Real.rpow_natCast, ← Real.rpow_mul ht]
  norm_num

private lemma cbrtR_zero : cbrtR 0 = 0 := by
  simp [cbrtR]

private lemma normSqC_nonneg (z : C3) : 0 ≤ normSqC z :=
  add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    (Complex.normSq_nonneg _)

private lemma normSqC_eq_zero_iff (z : C3) : normSqC z = 0 ↔ z = 0 := by
  constructor
  · intro h
    unfold normSqC at h
    have h01 : 0 ≤ Complex.normSq (z 0) + Complex.normSq (z 1) :=
      add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    have h2 : Complex.normSq (z 2) = 0 := by linarith [Complex.normSq_nonneg (z 2)]
    have h01' : Complex.normSq (z 0) + Complex.normSq (z 1) = 0 := by linarith
    have h0 : Complex.normSq (z 0) = 0 := by
      linarith [Complex.normSq_nonneg (z 0), Complex.normSq_nonneg (z 1)]
    have h1 : Complex.normSq (z 1) = 0 := by linarith
    ext i
    fin_cases i
    · exact Complex.normSq_eq_zero.mp h0
    · exact Complex.normSq_eq_zero.mp h1
    · exact Complex.normSq_eq_zero.mp h2
  · rintro rfl
    simp [normSqC]

private lemma radC_pos_iff (z : C3) : 0 < radC z ↔ z ≠ 0 := by
  rw [radC, Real.sqrt_pos, lt_iff_le_and_ne]
  simp only [normSqC_nonneg, true_and]
  rw [ne_comm, not_iff_not, normSqC_eq_zero_iff]

private lemma radC_sq (z : C3) : radC z ^ 2 = normSqC z :=
  Real.sq_sqrt (normSqC_nonneg z)

private lemma normSq_dotC_add_four_cross (z : C3) :
    Complex.normSq (dotC z z) + 4 * normSqR (crossR (reV z) (imV z)) = normSqC z ^ 2 := by
  simp only [dotC, normSqC, normSqR, dotR, crossR, reV, imV, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  ring

private lemma norm_dotC_le_normSqC (z : C3) : ‖dotC z z‖ ≤ normSqC z := by
  have hsq : ‖dotC z z‖ ^ 2 ≤ normSqC z ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← normSq_dotC_add_four_cross z]
    have hcr : 0 ≤ normSqR (crossR (reV z) (imV z)) := by
      simp only [normSqR, dotR]
      nlinarith [sq_nonneg (crossR (reV z) (imV z) 0),
        sq_nonneg (crossR (reV z) (imV z) 1), sq_nonneg (crossR (reV z) (imV z) 2)]
    linarith
  nlinarith [norm_nonneg (dotC z z), normSqC_nonneg z]

private lemma crossR_smul_unit (z : C3) (μ : ℂ) (hμ : Complex.normSq μ = 1) :
    crossR (reV (fun i => μ * z i)) (imV (fun i => μ * z i)) = crossR (reV z) (imV z) := by
  have hμ' : μ.re * μ.re + μ.im * μ.im = 1 := by
    simpa [Complex.normSq_apply] using hμ
  ext i
  fin_cases i
  · dsimp [crossR, reV, imV]; simp only [Complex.mul_re, Complex.mul_im]
    calc (μ.re * (z 1).re - μ.im * (z 1).im) * (μ.re * (z 2).im + μ.im * (z 2).re) -
          (μ.re * (z 2).re - μ.im * (z 2).im) * (μ.re * (z 1).im + μ.im * (z 1).re)
        = (μ.re * μ.re + μ.im * μ.im) * ((z 1).re * (z 2).im - (z 2).re * (z 1).im) := by ring
      _ = (z 1).re * (z 2).im - (z 2).re * (z 1).im := by rw [hμ', one_mul]
  · dsimp [crossR, reV, imV]; simp only [Complex.mul_re, Complex.mul_im]
    calc (μ.re * (z 2).re - μ.im * (z 2).im) * (μ.re * (z 0).im + μ.im * (z 0).re) -
          (μ.re * (z 0).re - μ.im * (z 0).im) * (μ.re * (z 2).im + μ.im * (z 2).re)
        = (μ.re * μ.re + μ.im * μ.im) * ((z 2).re * (z 0).im - (z 0).re * (z 2).im) := by ring
      _ = (z 2).re * (z 0).im - (z 0).re * (z 2).im := by rw [hμ', one_mul]
  · dsimp [crossR, reV, imV]; simp only [Complex.mul_re, Complex.mul_im]
    calc (μ.re * (z 0).re - μ.im * (z 0).im) * (μ.re * (z 1).im + μ.im * (z 1).re) -
          (μ.re * (z 1).re - μ.im * (z 1).im) * (μ.re * (z 0).im + μ.im * (z 0).re)
        = (μ.re * μ.re + μ.im * μ.im) * ((z 0).re * (z 1).im - (z 1).re * (z 0).im) := by ring
      _ = (z 0).re * (z 1).im - (z 1).re * (z 0).im := by rw [hμ', one_mul]

private lemma normSqC_smul_unit (z : C3) (μ : ℂ) (hμ : Complex.normSq μ = 1) :
    normSqC (fun i => μ * z i) = normSqC z := by
  simp only [normSqC, map_mul, hμ, one_mul]

private def proj3 (p : Fin 4 → ℂ) : C3 := fun i => p i.castSucc

private lemma variety_eq_dotC (p : Variety) : dotC (proj3 p.1) (proj3 p.1) + p.1 3 ^ 3 = 0 := by
  have h : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 + p.1 3 ^ 3 = 0 := by
    have hp := p.2
    simp only [varietySet, Set.mem_ofPred_eq, brieskornPoly, map_add, map_pow,
      MvPolynomial.eval_X] at hp
    exact hp
  change p.1 0 * p.1 0 + p.1 1 * p.1 1 + p.1 2 * p.1 2 + p.1 3 ^ 3 = 0
  rw [sq, sq, sq] at h
  exact h

private lemma norm_w_cube_eq_norm_dotC (p : Variety) :
    ‖p.1 3‖ ^ 3 = ‖dotC (proj3 p.1) (proj3 p.1)‖ := by
  have h := variety_eq_dotC p
  have heq : p.1 3 ^ 3 = -dotC (proj3 p.1) (proj3 p.1) := eq_neg_of_add_eq_zero_right h
  calc ‖p.1 3‖ ^ 3 = ‖p.1 3 ^ 3‖ := (norm_pow _ 3).symm
    _ = ‖-dotC (proj3 p.1) (proj3 p.1)‖ := by rw [heq]
    _ = ‖dotC (proj3 p.1) (proj3 p.1)‖ := norm_neg _

private lemma proj3_eq_zero_iff (p : Variety) : proj3 p.1 = 0 ↔ p = origin := by
  constructor
  · intro h
    apply Subtype.ext
    ext i
    fin_cases i
    · exact congrFun h 0
    · exact congrFun h 1
    · exact congrFun h 2
    · have hw := variety_eq_dotC p
      rw [h] at hw
      simp [dotC] at hw
      exact hw
  · rintro rfl
    ext i
    simp [proj3, origin]

/-- Explicit closed-form forward map `Phi : Variety -> C^3`. -/
private noncomputable def phiCore (z : C3) (w : ℂ) : C3 :=
  if w = 0 then z
  else
    let r : ℝ := radC z
    let s : ℝ := ‖w‖ ^ 3 / normSqC z
    let ζ : ℂ := w / (‖w‖ : ℂ)
    let c : ℝ := ζ.re
    let sn : ℝ := ζ.im
    let uRot : C3 := fun i => (starRingEnd ℂ ζ * z i + ζ ^ 2 * starRingEnd ℂ (z i)) / 2
    let vRot : C3 := fun i => (starRingEnd ℂ ζ * z i - ζ ^ 2 * starRingEnd ℂ (z i)) / (2 * Complex.I)
    let coefU : ℂ := (((1 - s) * c - s : ℝ) : ℂ) +
      Complex.I * ((Real.sqrt (1 - s ^ 2) * sn : ℝ) : ℂ)
    let coefV : ℂ := ((-Real.sqrt ((1 - s) / (1 + s)) * (1 - s) * sn : ℝ) : ℂ) +
      Complex.I * (((1 - s) * c + s : ℝ) : ℂ)
    let coefE3 : ℂ :=
      (-(2 * Real.sqrt s / (r * Real.sqrt (1 + s)) : ℝ) : ℂ) *
        ((ζ + 1) * (Real.sqrt ((1 - s) / 2) : ℂ) +
          (ζ - 1) * (Real.sqrt ((1 + s) / 2) : ℂ))
    let cr : C3 := ofRealV (crossR (reV z) (imV z))
    fun i => coefU * uRot i + coefV * vRot i + coefE3 * cr i

private noncomputable def phiMap (p : Variety) : C3 :=
  phiCore (proj3 p.1) (p.1 3)

/-- Explicit closed-form inverse map `Psi : C^3 -> C^4`. -/
private noncomputable def psiW (y : C3) : ℂ :=
  let yy := dotC y y
  if yy = 0 then 0
  else -(cbrtR ‖yy‖ : ℂ) * (yy / (‖yy‖ : ℂ))

private noncomputable def psiZ (y : C3) : C3 :=
  let yy := dotC y y
  if yy = 0 then y
  else
    let r : ℝ := radC y
    let s : ℝ := ‖yy‖ / normSqC y
    let ζ : ℂ := -(yy / (‖yy‖ : ℂ))
    let c : ℝ := ζ.re
    let sn : ℝ := ζ.im
    let aRot : C3 := fun i => (ζ * y i + ζ ^ 2 * starRingEnd ℂ (y i)) / 2
    let bRot : C3 := fun i => (ζ * y i - ζ ^ 2 * starRingEnd ℂ (y i)) / (2 * Complex.I)
    let coefA : ℂ := (((1 - s) * c - s : ℝ) : ℂ) -
      Complex.I * ((Real.sqrt (1 - s ^ 2) * sn : ℝ) : ℂ)
    let coefB : ℂ := ((Real.sqrt ((1 - s) / (1 + s)) * (1 - s) * sn : ℝ) : ℂ) +
      Complex.I * (((1 - s) * c + s : ℝ) : ℂ)
    let coefE3 : ℂ :=
      ((2 * Real.sqrt s / (r * Real.sqrt (1 + s)) : ℝ) : ℂ) *
        ((ζ ^ 2 + ζ) * (Real.sqrt ((1 - s) / 2) : ℂ) -
          (ζ ^ 2 - ζ) * (Real.sqrt ((1 + s) / 2) : ℂ))
    let cr : C3 := ofRealV (crossR (reV y) (imV y))
    fun i => coefA * aRot i + coefB * bRot i + coefE3 * cr i

private noncomputable def psiVec (y : C3) : Fin 4 → ℂ
  | ⟨0, _⟩ => psiZ y 0
  | ⟨1, _⟩ => psiZ y 1
  | ⟨2, _⟩ => psiZ y 2
  | ⟨3, _⟩ => psiW y

/-! ### Quaternion SO(3) Frame Calculus for Exact Inverses -/

private def matMulVec (M : Matrix (Fin 3) (Fin 3) ℝ) (v : C3) : C3 :=
  fun i => (M i 0 : ℂ) * v 0 + (M i 1 : ℂ) * v 1 + (M i 2 : ℂ) * v 2

private def frameMat (e1 e2 e3 : R3Vec) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match j with
    | ⟨0, _⟩ => e1 i
    | ⟨1, _⟩ => e2 i
    | ⟨2, _⟩ => e3 i

private noncomputable def rotM (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a ^ 2 - b ^ 2 - c ^ 2, -2 * a * c, 2 * a * b;
     2 * a * c, a ^ 2 + b ^ 2 - c ^ 2, 2 * b * c;
     -2 * a * b, 2 * b * c, a ^ 2 - b ^ 2 + c ^ 2]

private lemma rotM_orth (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    rotM a b c * (rotM a b c)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotM, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;>
    first
    | linear_combination (a ^ 2 + b ^ 2 + c ^ 2 + 1) * h
    | ring1

private lemma rotM_det (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    (rotM a b c).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [rotM]
  linear_combination ((a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2) + 1) * h

private noncomputable def quatMat (s α β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rotM (Real.sqrt (1 - s) * α) (Real.sqrt s) (-Real.sqrt (1 - s) * β)

private lemma quatMat_sum {s α β : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hαβ : α ^ 2 + β ^ 2 = 1) :
    (Real.sqrt (1 - s) * α) ^ 2 + Real.sqrt s ^ 2 + (-Real.sqrt (1 - s) * β) ^ 2 = 1 := by
  have hA : Real.sqrt (1 - s) ^ 2 = 1 - s := Real.sq_sqrt (by linarith)
  have hS : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0
  linear_combination Real.sqrt (1 - s) ^ 2 * hαβ + hA + hS

private lemma quatMat_mul_transpose {s α β : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hαβ : α ^ 2 + β ^ 2 = 1) :
    quatMat s α β * (quatMat s α β)ᵀ = 1 :=
  rotM_orth _ _ _ (quatMat_sum hs0 hs1 hαβ)

private lemma quatMat_transpose_mul {s α β : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hαβ : α ^ 2 + β ^ 2 = 1) :
    (quatMat s α β)ᵀ * quatMat s α β = 1 := by
  have h := quatMat_mul_transpose hs0 hs1 hαβ
  exact mul_eq_one_comm.mp h

private lemma quatMat_det {s α β : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hαβ : α ^ 2 + β ^ 2 = 1) :
    (quatMat s α β).det = 1 :=
  rotM_det _ _ _ (quatMat_sum hs0 hs1 hαβ)

private lemma exists_unit_sqrt (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    ∃ η : ℂ, η ^ 2 = ζ ∧ ‖η‖ = 1 := by
  let η : ℂ := Complex.exp ((Complex.arg ζ / 2 : ℝ) * Complex.I)
  refine ⟨η, ?_, ?_⟩
  · have hsq : η ^ 2 = Complex.exp ((Complex.arg ζ : ℂ) * Complex.I) := by
      simp only [η, sq, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hsq]
    have habs := Complex.norm_mul_exp_arg_mul_I ζ
    rw [hζ, Complex.ofReal_one, one_mul] at habs
    exact habs
  · exact Complex.norm_exp_ofReal_mul_I (Complex.arg ζ / 2)

private lemma matMulVec_assoc (M N : Matrix (Fin 3) (Fin 3) ℝ) (v : C3) :
    matMulVec M (matMulVec N v) = matMulVec (M * N) v := by
  ext i
  simp only [matMulVec, Matrix.mul_apply, Fin.sum_univ_three]
  push_cast
  ring

private lemma matMulVec_one (v : C3) : matMulVec 1 v = v := by
  ext i
  fin_cases i <;> dsimp [matMulVec] <;> simp

private lemma normSqC_matMulVec_orth {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : Mᵀ * M = 1) (v : C3) : normSqC (matMulVec M v) = normSqC v := by
  have hcol : ∀ j k : Fin 3, M 0 j * M 0 k + M 1 j * M 1 k + M 2 j * M 2 k =
      if j = k then 1 else 0 := by
    intro j k
    have hjk := congrFun (congrFun hM j) k
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three] using hjk
  simp only [normSqC, matMulVec, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero]
  have h00 := hcol 0 0; have h11 := hcol 1 1; have h22 := hcol 2 2
  have h01 := hcol 0 1; have h02 := hcol 0 2; have h12 := hcol 1 2
  simp only [↓reduceIte, Fin.reduceEq] at h00 h11 h22 h01 h02 h12
  calc
    (M 0 0 * (v 0).re + M 0 1 * (v 1).re + M 0 2 * (v 2).re) *
        (M 0 0 * (v 0).re + M 0 1 * (v 1).re + M 0 2 * (v 2).re) +
      (M 0 0 * (v 0).im + M 0 1 * (v 1).im + M 0 2 * (v 2).im) *
        (M 0 0 * (v 0).im + M 0 1 * (v 1).im + M 0 2 * (v 2).im) +
      ((M 1 0 * (v 0).re + M 1 1 * (v 1).re + M 1 2 * (v 2).re) *
          (M 1 0 * (v 0).re + M 1 1 * (v 1).re + M 1 2 * (v 2).re) +
        (M 1 0 * (v 0).im + M 1 1 * (v 1).im + M 1 2 * (v 2).im) *
          (M 1 0 * (v 0).im + M 1 1 * (v 1).im + M 1 2 * (v 2).im)) +
      ((M 2 0 * (v 0).re + M 2 1 * (v 1).re + M 2 2 * (v 2).re) *
          (M 2 0 * (v 0).re + M 2 1 * (v 1).re + M 2 2 * (v 2).re) +
        (M 2 0 * (v 0).im + M 2 1 * (v 1).im + M 2 2 * (v 2).im) *
          (M 2 0 * (v 0).im + M 2 1 * (v 1).im + M 2 2 * (v 2).im))
      = (M 0 0 * M 0 0 + M 1 0 * M 1 0 + M 2 0 * M 2 0) * ((v 0).re * (v 0).re + (v 0).im * (v 0).im) +
        (M 0 1 * M 0 1 + M 1 1 * M 1 1 + M 2 1 * M 2 1) * ((v 1).re * (v 1).re + (v 1).im * (v 1).im) +
        (M 0 2 * M 0 2 + M 1 2 * M 1 2 + M 2 2 * M 2 2) * ((v 2).re * (v 2).re + (v 2).im * (v 2).im) +
        2 * (M 0 0 * M 0 1 + M 1 0 * M 1 1 + M 2 0 * M 2 1) * ((v 0).re * (v 1).re + (v 0).im * (v 1).im) +
        2 * (M 0 0 * M 0 2 + M 1 0 * M 1 2 + M 2 0 * M 2 2) * ((v 0).re * (v 2).re + (v 0).im * (v 2).im) +
        2 * (M 0 1 * M 0 2 + M 1 1 * M 1 2 + M 2 1 * M 2 2) * ((v 1).re * (v 2).re + (v 1).im * (v 2).im) := by
          ring
    _ = ((v 0).re * (v 0).re + (v 0).im * (v 0).im) +
        ((v 1).re * (v 1).re + (v 1).im * (v 1).im) +
        ((v 2).re * (v 2).re + (v 2).im * (v 2).im) := by
          rw [h00, h11, h22, h01, h02, h12]; ring

private lemma dotC_matMulVec_orth {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : Mᵀ * M = 1) (v : C3) : dotC (matMulVec M v) (matMulVec M v) = dotC v v := by
  have hcol : ∀ j k : Fin 3, M 0 j * M 0 k + M 1 j * M 1 k + M 2 j * M 2 k =
      if j = k then 1 else 0 := by
    intro j k
    have hjk := congrFun (congrFun hM j) k
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three] using hjk
  have h00 : ((M 0 0 * M 0 0 + M 1 0 * M 1 0 + M 2 0 * M 2 0 : ℝ) : ℂ) = 1 := by
    have := hcol 0 0; simp at this; exact_mod_cast this
  have h11 : ((M 0 1 * M 0 1 + M 1 1 * M 1 1 + M 2 1 * M 2 1 : ℝ) : ℂ) = 1 := by
    have := hcol 1 1; simp at this; exact_mod_cast this
  have h22 : ((M 0 2 * M 0 2 + M 1 2 * M 1 2 + M 2 2 * M 2 2 : ℝ) : ℂ) = 1 := by
    have := hcol 2 2; simp at this; exact_mod_cast this
  have h01 : ((M 0 0 * M 0 1 + M 1 0 * M 1 1 + M 2 0 * M 2 1 : ℝ) : ℂ) = 0 := by
    have := hcol 0 1; simp at this; exact_mod_cast this
  have h02 : ((M 0 0 * M 0 2 + M 1 0 * M 1 2 + M 2 0 * M 2 2 : ℝ) : ℂ) = 0 := by
    have := hcol 0 2; simp at this; exact_mod_cast this
  have h12 : ((M 0 1 * M 0 2 + M 1 1 * M 1 2 + M 2 1 * M 2 2 : ℝ) : ℂ) = 0 := by
    have := hcol 1 2; simp at this; exact_mod_cast this
  simp only [dotC, matMulVec]
  push_cast at h00 h11 h22 h01 h02 h12
  calc
    ((M 0 0 : ℂ) * v 0 + (M 0 1 : ℂ) * v 1 + (M 0 2 : ℂ) * v 2) *
        ((M 0 0 : ℂ) * v 0 + (M 0 1 : ℂ) * v 1 + (M 0 2 : ℂ) * v 2) +
      ((M 1 0 : ℂ) * v 0 + (M 1 1 : ℂ) * v 1 + (M 1 2 : ℂ) * v 2) *
        ((M 1 0 : ℂ) * v 0 + (M 1 1 : ℂ) * v 1 + (M 1 2 : ℂ) * v 2) +
      ((M 2 0 : ℂ) * v 0 + (M 2 1 : ℂ) * v 1 + (M 2 2 : ℂ) * v 2) *
        ((M 2 0 : ℂ) * v 0 + (M 2 1 : ℂ) * v 1 + (M 2 2 : ℂ) * v 2)
      = ((M 0 0 : ℂ) * M 0 0 + M 1 0 * M 1 0 + M 2 0 * M 2 0) * (v 0 * v 0) +
        ((M 0 1 : ℂ) * M 0 1 + M 1 1 * M 1 1 + M 2 1 * M 2 1) * (v 1 * v 1) +
        ((M 0 2 : ℂ) * M 0 2 + M 1 2 * M 1 2 + M 2 2 * M 2 2) * (v 2 * v 2) +
        2 * ((M 0 0 : ℂ) * M 0 1 + M 1 0 * M 1 1 + M 2 0 * M 2 1) * (v 0 * v 1) +
        2 * ((M 0 0 : ℂ) * M 0 2 + M 1 0 * M 1 2 + M 2 0 * M 2 2) * (v 0 * v 2) +
        2 * ((M 0 1 : ℂ) * M 0 2 + M 1 1 * M 1 2 + M 2 1 * M 2 2) * (v 1 * v 2) := by ring
    _ = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := by rw [h00, h11, h22, h01, h02, h12]; ring

private lemma crossR_matMulVec_SO3 {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : Mᵀ * M = 1) (hdet : M.det = 1) (u v : R3Vec) :
    crossR (fun i => M i 0 * u 0 + M i 1 * u 1 + M i 2 * u 2)
           (fun i => M i 0 * v 0 + M i 1 * v 1 + M i 2 * v 2) =
    fun i => M i 0 * crossR u v 0 + M i 1 * crossR u v 1 + M i 2 * crossR u v 2 := by
  have hMMT : M * Mᵀ = 1 := mul_eq_one_comm.mp hM
  have hadj : M.adjugate = Mᵀ := by
    have h1 := Matrix.mul_adjugate M
    rw [hdet, one_smul] at h1
    calc M.adjugate = 1 * M.adjugate := (Matrix.one_mul _).symm
      _ = (Mᵀ * M) * M.adjugate := by rw [hM]
      _ = Mᵀ * (M * M.adjugate) := Matrix.mul_assoc _ _ _
      _ = Mᵀ := by rw [h1, Matrix.mul_one]
  have hcof : ∀ i j : Fin 3, M.adjugate j i = M i j := fun i j => by
    rw [hadj]; rfl
  ext i
  fin_cases i
  · have h00 : M 1 1 * M 2 2 - M 1 2 * M 2 1 = M 0 0 := by
      have := hcof 0 0; rw [Matrix.adjugate_fin_three] at this; exact this
    have h01 : -(M 1 0 * M 2 2) + M 1 2 * M 2 0 = M 0 1 := by
      have := hcof 0 1; rw [Matrix.adjugate_fin_three] at this; exact this
    have h02 : M 1 0 * M 2 1 - M 1 1 * M 2 0 = M 0 2 := by
      have := hcof 0 2; rw [Matrix.adjugate_fin_three] at this; exact this
    dsimp [crossR]
    calc (M 1 0 * u 0 + M 1 1 * u 1 + M 1 2 * u 2) * (M 2 0 * v 0 + M 2 1 * v 1 + M 2 2 * v 2) -
          (M 2 0 * u 0 + M 2 1 * u 1 + M 2 2 * u 2) * (M 1 0 * v 0 + M 1 1 * v 1 + M 1 2 * v 2)
        = (M 1 1 * M 2 2 - M 1 2 * M 2 1) * (u 1 * v 2 - u 2 * v 1) +
          (-(M 1 0 * M 2 2) + M 1 2 * M 2 0) * (u 2 * v 0 - u 0 * v 2) +
          (M 1 0 * M 2 1 - M 1 1 * M 2 0) * (u 0 * v 1 - u 1 * v 0) := by ring
      _ = M 0 0 * (u 1 * v 2 - u 2 * v 1) + M 0 1 * (u 2 * v 0 - u 0 * v 2) +
          M 0 2 * (u 0 * v 1 - u 1 * v 0) := by rw [h00, h01, h02]
  · have h10 : -(M 0 1 * M 2 2) + M 0 2 * M 2 1 = M 1 0 := by
      have := hcof 1 0; rw [Matrix.adjugate_fin_three] at this; exact this
    have h11 : M 0 0 * M 2 2 - M 0 2 * M 2 0 = M 1 1 := by
      have := hcof 1 1; rw [Matrix.adjugate_fin_three] at this; exact this
    have h12 : -(M 0 0 * M 2 1) + M 0 1 * M 2 0 = M 1 2 := by
      have := hcof 1 2; rw [Matrix.adjugate_fin_three] at this; exact this
    dsimp [crossR]
    calc (M 2 0 * u 0 + M 2 1 * u 1 + M 2 2 * u 2) * (M 0 0 * v 0 + M 0 1 * v 1 + M 0 2 * v 2) -
          (M 0 0 * u 0 + M 0 1 * u 1 + M 0 2 * u 2) * (M 2 0 * v 0 + M 2 1 * v 1 + M 2 2 * v 2)
        = (-(M 0 1 * M 2 2) + M 0 2 * M 2 1) * (u 1 * v 2 - u 2 * v 1) +
          (M 0 0 * M 2 2 - M 0 2 * M 2 0) * (u 2 * v 0 - u 0 * v 2) +
          (-(M 0 0 * M 2 1) + M 0 1 * M 2 0) * (u 0 * v 1 - u 1 * v 0) := by ring
      _ = M 1 0 * (u 1 * v 2 - u 2 * v 1) + M 1 1 * (u 2 * v 0 - u 0 * v 2) +
          M 1 2 * (u 0 * v 1 - u 1 * v 0) := by rw [h10, h11, h12]
  · have h20 : M 0 1 * M 1 2 - M 0 2 * M 1 1 = M 2 0 := by
      have := hcof 2 0; rw [Matrix.adjugate_fin_three] at this; exact this
    have h21 : -(M 0 0 * M 1 2) + M 0 2 * M 1 0 = M 2 1 := by
      have := hcof 2 1; rw [Matrix.adjugate_fin_three] at this; exact this
    have h22 : M 0 0 * M 1 1 - M 0 1 * M 1 0 = M 2 2 := by
      have := hcof 2 2; rw [Matrix.adjugate_fin_three] at this; exact this
    dsimp [crossR]
    calc (M 0 0 * u 0 + M 0 1 * u 1 + M 0 2 * u 2) * (M 1 0 * v 0 + M 1 1 * v 1 + M 1 2 * v 2) -
          (M 1 0 * u 0 + M 1 1 * u 1 + M 1 2 * u 2) * (M 0 0 * v 0 + M 0 1 * v 1 + M 0 2 * v 2)
        = (M 0 1 * M 1 2 - M 0 2 * M 1 1) * (u 1 * v 2 - u 2 * v 1) +
          (-(M 0 0 * M 1 2) + M 0 2 * M 1 0) * (u 2 * v 0 - u 0 * v 2) +
          (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (u 0 * v 1 - u 1 * v 0) := by ring
      _ = M 2 0 * (u 1 * v 2 - u 2 * v 1) + M 2 1 * (u 2 * v 0 - u 0 * v 2) +
          M 2 2 * (u 0 * v 1 - u 1 * v 0) := by rw [h20, h21, h22]

private noncomputable def stdVec (s : ℝ) : C3
  | ⟨0, _⟩ => (Real.sqrt ((1 - s) / 2) : ℂ)
  | ⟨1, _⟩ => Complex.I * (Real.sqrt ((1 + s) / 2) : ℂ)
  | ⟨2, _⟩ => 0

private lemma normSqC_stdVec {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    normSqC (stdVec s) = 1 := by
  simp only [normSqC, stdVec, Complex.normSq_ofReal, Complex.normSq_mul, Complex.normSq_I,
    one_mul, Complex.normSq_zero, add_zero]
  rw [← sq, ← sq, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  ring

private lemma dotC_stdVec {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    dotC (stdVec s) (stdVec s) = -(s : ℂ) := by
  simp only [dotC, stdVec, mul_zero, add_zero]
  have h1 : (Real.sqrt ((1 - s) / 2) : ℂ) * (Real.sqrt ((1 - s) / 2) : ℂ) =
      (((1 - s) / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  have h2 : (Real.sqrt ((1 + s) / 2) : ℂ) * (Real.sqrt ((1 + s) / 2) : ℂ) =
      (((1 + s) / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  calc (Real.sqrt ((1 - s) / 2) : ℂ) * (Real.sqrt ((1 - s) / 2) : ℂ) +
        Complex.I * (Real.sqrt ((1 + s) / 2) : ℂ) * (Complex.I * (Real.sqrt ((1 + s) / 2) : ℂ))
      = (Real.sqrt ((1 - s) / 2) : ℂ) * (Real.sqrt ((1 - s) / 2) : ℂ) +
        Complex.I ^ 2 * ((Real.sqrt ((1 + s) / 2) : ℂ) * (Real.sqrt ((1 + s) / 2) : ℂ)) := by ring
    _ = (((1 - s) / 2 : ℝ) : ℂ) + Complex.I ^ 2 * (((1 + s) / 2 : ℝ) : ℂ) := by rw [h1, h2]
    _ = -(s : ℂ) := by rw [Complex.I_sq]; push_cast; ring

private lemma build_SO3_frame {z : C3} {r s : ℝ} {μ : ℂ}
    (hr : 0 < r) (hs0 : 0 < s) (hs1 : s < 1) (hμ : ‖μ‖ = 1)
    (hnorm : normSqC z = r ^ 2) (hdot : dotC z z = -((r ^ 2 * s : ℝ) : ℂ) * μ ^ 2) :
    ∃ M : Matrix (Fin 3) (Fin 3) ℝ,
      Mᵀ * M = 1 ∧ M.det = 1 ∧
      z = fun i => (r : ℂ) * μ * matMulVec M (stdVec s) i := by
  let zt : C3 := fun i => starRingEnd ℂ μ * z i
  let u : R3Vec := reV zt
  let v : R3Vec := imV zt
  have hμnsq : Complex.normSq μ = 1 := by rw [Complex.normSq_eq_norm_sq, hμ, one_pow]
  have hμconj : starRingEnd ℂ μ * μ = 1 := by
    rw [mul_comm, Complex.mul_conj, hμnsq, Complex.ofReal_one]
  have hzt_norm : normSqC zt = r ^ 2 := by
    have hconj : Complex.normSq (starRingEnd ℂ μ) = 1 := by simp [hμnsq]
    simpa [zt] using (normSqC_smul_unit z (starRingEnd ℂ μ) hconj).trans hnorm
  have hzt_dot : dotC zt zt = -((r ^ 2 * s : ℝ) : ℂ) := by
    have h1 : dotC zt zt = (starRingEnd ℂ μ) ^ 2 * dotC z z := by
      simp only [dotC, zt]; ring
    rw [h1, hdot]
    calc (starRingEnd ℂ μ) ^ 2 * (-((r ^ 2 * s : ℝ) : ℂ) * μ ^ 2)
        = -((r ^ 2 * s : ℝ) : ℂ) * (starRingEnd ℂ μ * μ) ^ 2 := by ring
      _ = -((r ^ 2 * s : ℝ) : ℂ) := by rw [hμconj, one_pow, mul_one]
  have huv_dot : dotR u v = 0 := by
    have him := congrArg Complex.im hzt_dot
    simp only [dotC, Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.ofReal_im,
      neg_zero] at him
    have : 2 * dotR u v = 0 := by
      simp only [dotR, u, v, reV, imV]
      linarith
    linarith
  have huv_sub : normSqR u - normSqR v = -(r ^ 2 * s) := by
    have hre := congrArg Complex.re hzt_dot
    simp only [dotC, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re] at hre
    simp only [normSqR, dotR, u, v, reV, imV]
    linarith
  have huv_add : normSqR u + normSqR v = r ^ 2 := by
    simp only [normSqR, dotR, u, v, reV, imV]
    simp only [normSqC, Complex.normSq_apply] at hzt_norm
    linarith
  have hu_sq : normSqR u = r ^ 2 * ((1 - s) / 2) := by linarith
  have hv_sq : normSqR v = r ^ 2 * ((1 + s) / 2) := by linarith
  let p : ℝ := r * Real.sqrt ((1 - s) / 2)
  let q : ℝ := r * Real.sqrt ((1 + s) / 2)
  have hp_pos : 0 < p := mul_pos hr (Real.sqrt_pos.mpr (by linarith))
  have hq_pos : 0 < q := mul_pos hr (Real.sqrt_pos.mpr (by linarith))
  have hp_sq : p ^ 2 = normSqR u := by
    rw [hu_sq]; dsimp [p]; rw [mul_pow, Real.sq_sqrt (by linarith)]
  have hq_sq : q ^ 2 = normSqR v := by
    rw [hv_sq]; dsimp [q]; rw [mul_pow, Real.sq_sqrt (by linarith)]
  let e1 : R3Vec := fun i => u i / p
  let e2 : R3Vec := fun i => v i / q
  let e3 : R3Vec := crossR e1 e2
  have he11 : dotR e1 e1 = 1 := by
    simp only [dotR, e1]
    have : u 0 / p * (u 0 / p) + u 1 / p * (u 1 / p) + u 2 / p * (u 2 / p) = normSqR u / p ^ 2 := by
      simp only [normSqR, dotR]; ring
    rw [this, ← hp_sq, div_self (pow_ne_zero 2 hp_pos.ne')]
  have he22 : dotR e2 e2 = 1 := by
    simp only [dotR, e2]
    have : v 0 / q * (v 0 / q) + v 1 / q * (v 1 / q) + v 2 / q * (v 2 / q) = normSqR v / q ^ 2 := by
      simp only [normSqR, dotR]; ring
    rw [this, ← hq_sq, div_self (pow_ne_zero 2 hq_pos.ne')]
  have he12 : dotR e1 e2 = 0 := by
    simp only [dotR, e1, e2]
    have : u 0 / p * (v 0 / q) + u 1 / p * (v 1 / q) + u 2 / p * (v 2 / q) = dotR u v / (p * q) := by
      simp only [dotR]; ring
    rw [this, huv_dot, zero_div]
  have he13 : dotR e1 e3 = 0 := by
    simp only [dotR, e3, crossR]
    ring
  have he23 : dotR e2 e3 = 0 := by
    simp only [dotR, e3, crossR]
    ring
  have he33 : dotR e3 e3 = 1 := by
    have hlag : dotR e3 e3 = dotR e1 e1 * dotR e2 e2 - dotR e1 e2 ^ 2 := by
      simp only [dotR, e3, crossR]
      ring
    rw [hlag, he11, he22, he12]; ring
  let M := frameMat e1 e2 e3
  refine ⟨M, ?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      (dsimp [M, frameMat, Matrix.transpose_apply, Matrix.one_apply]
       first
       | exact he11
       | exact he22
       | exact he33
       | exact he12
       | exact he13
       | exact he23
       | (rw [show e2 0 * e1 0 + e2 1 * e1 1 + e2 2 * e1 2 = dotR e1 e2 by simp [dotR]; ring]; exact he12)
       | (rw [show e3 0 * e1 0 + e3 1 * e1 1 + e3 2 * e1 2 = dotR e1 e3 by simp [dotR]; ring]; exact he13)
       | (rw [show e3 0 * e2 0 + e3 1 * e2 1 + e3 2 * e2 2 = dotR e2 e3 by simp [dotR]; ring]; exact he23))
  · rw [Matrix.det_fin_three]
    dsimp [M, frameMat]
    calc e1 0 * e2 1 * e3 2 - e1 0 * e3 1 * e2 2 - e2 0 * e1 1 * e3 2 + e2 0 * e3 1 * e1 2 +
          e3 0 * e1 1 * e2 2 - e3 0 * e2 1 * e1 2
        = dotR e3 e3 := by simp only [dotR, e3, crossR]; ring
      _ = 1 := he33
  · ext i
    simp only [matMulVec, M, frameMat, Matrix.of_apply, stdVec, mul_zero, add_zero]
    have hzi : z i = μ * zt i := by
      simp only [zt]
      calc z i = 1 * z i := (one_mul _).symm
        _ = (μ * starRingEnd ℂ μ) * z i := by rw [mul_comm μ, hμconj]
        _ = μ * (starRingEnd ℂ μ * z i) := mul_assoc _ _ _
    have hzti : zt i = (u i : ℂ) + Complex.I * (v i : ℂ) := by
      simp only [u, v, reV, imV]
      exact (Complex.re_add_im (zt i)).symm.trans (by ring)
    have he1p : (r : ℂ) * ((e1 i : ℂ) * (Real.sqrt ((1 - s) / 2) : ℂ)) = (u i : ℂ) := by
      dsimp [e1, p]
      push_cast
      have hne : (r : ℂ) * (Real.sqrt ((1 - s) / 2) : ℂ) ≠ 0 := by
        exact_mod_cast hp_pos.ne'
      calc (r : ℂ) * ((u i : ℂ) / ((r : ℂ) * (Real.sqrt ((1 - s) / 2) : ℂ)) *
              (Real.sqrt ((1 - s) / 2) : ℂ))
          = (u i : ℂ) * (((r : ℂ) * (Real.sqrt ((1 - s) / 2) : ℂ)) /
              ((r : ℂ) * (Real.sqrt ((1 - s) / 2) : ℂ))) := by ring
        _ = (u i : ℂ) := by rw [div_self hne, mul_one]
    have he2q : (r : ℂ) * ((e2 i : ℂ) * (Complex.I * (Real.sqrt ((1 + s) / 2) : ℂ))) =
        Complex.I * (v i : ℂ) := by
      dsimp [e2, q]
      push_cast
      have hne : (r : ℂ) * (Real.sqrt ((1 + s) / 2) : ℂ) ≠ 0 := by
        exact_mod_cast hq_pos.ne'
      calc (r : ℂ) * ((v i : ℂ) / ((r : ℂ) * (Real.sqrt ((1 + s) / 2) : ℂ)) *
              (Complex.I * (Real.sqrt ((1 + s) / 2) : ℂ)))
          = Complex.I * (v i : ℂ) * (((r : ℂ) * (Real.sqrt ((1 + s) / 2) : ℂ)) /
              ((r : ℂ) * (Real.sqrt ((1 + s) / 2) : ℂ))) := by ring
        _ = Complex.I * (v i : ℂ) := by rw [div_self hne, mul_one]
    rw [hzi, hzti]
    calc μ * ((u i : ℂ) + Complex.I * (v i : ℂ))
        = μ * ((r : ℂ) * ((e1 i : ℂ) * (Real.sqrt ((1 - s) / 2) : ℂ)) +
            (r : ℂ) * ((e2 i : ℂ) * (Complex.I * (Real.sqrt ((1 + s) / 2) : ℂ)))) := by
          rw [he1p, he2q]
      _ = (r : ℂ) * μ * ((e1 i : ℂ) * (Real.sqrt ((1 - s) / 2) : ℂ) +
            (e2 i : ℂ) * (Complex.I * (Real.sqrt ((1 + s) / 2) : ℂ))) := by ring

private lemma phiCore_eq_frame_formula {z : C3} {w : ℂ} {r s : ℝ} {η : ℂ}
    {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hr : 0 < r) (hs0 : 0 < s) (hs1 : s < 1)
    (hη : ‖η‖ = 1) (hw : w = ((r ^ 2 * s) ^ ((1 : ℝ) / 3) : ℝ) * η ^ 2)
    (hMorth : Mᵀ * M = 1) (hMdet : M.det = 1)
    (hz : z = fun i => (r : ℂ) * η ^ 3 * matMulVec M (stdVec s) i) :
    phiCore z w = fun i => (r : ℂ) * η * matMulVec (M * quatMat s η.re η.im) (stdVec s) i := by
  have hηnsq : Complex.normSq η = 1 := by rw [Complex.normSq_eq_norm_sq, hη, one_pow]
  have hηre_im : η.re ^ 2 + η.im ^ 2 = 1 := by
    have := hηnsq; rw [Complex.normSq_apply] at this; nlinarith
  have hηconj : starRingEnd ℂ η * η = 1 := by
    rw [mul_comm, Complex.mul_conj, hηnsq, Complex.ofReal_one]
  have hw_norm : ‖w‖ = (r ^ 2 * s) ^ ((1 : ℝ) / 3) := by
    rw [hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      norm_pow, hη, one_pow, mul_one]
  have hw_pos : 0 < ‖w‖ := by
    rw [hw_norm]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
  have hw_cube : ‖w‖ ^ 3 = r ^ 2 * s := by
    rw [hw_norm]
    exact cbrtR_cube (by positivity)
  have hz_normSq : normSqC z = r ^ 2 := by
    rw [hz]
    have h1 : Complex.normSq (η ^ 3) = 1 := by simp [hηnsq]
    have h2 : normSqC (fun i => (r : ℂ) * η ^ 3 * matMulVec M (stdVec s) i) =
        r ^ 2 * normSqC (matMulVec M (stdVec s)) := by
      simp only [normSqC, map_mul, Complex.normSq_ofReal, h1, mul_one]
      ring
    rw [h2, normSqC_matMulVec_orth hMorth, normSqC_stdVec hs0.le hs1.le, mul_one]
  have hrad : radC z = r := by rw [radC, hz_normSq, Real.sqrt_sq hr.le]
  have hs_eq : ‖w‖ ^ 3 / normSqC z = s := by
    rw [hw_cube, hz_normSq, mul_div_cancel_left₀ s (pow_ne_zero 2 hr.ne')]
  have hζ_eq : w / (‖w‖ : ℂ) = η ^ 2 := by
    rw [hw_norm, hw]
    have hne : (((r ^ 2 * s) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos (by positivity) ((1 : ℝ) / 3)).ne'
    field_simp [hne]
  have hζre : (η ^ 2).re = η.re ^ 2 - η.im ^ 2 := by
    simp [sq, Complex.mul_re]
  have hζim : (η ^ 2).im = 2 * η.re * η.im := by
    simp [sq, Complex.mul_im]; ring
  have hconj_std : ∀ i : Fin 3, starRingEnd ℂ (matMulVec M (stdVec s) i) =
      (M i 0 : ℂ) * (Real.sqrt ((1 - s) / 2) : ℂ) -
      (M i 1 : ℂ) * (Complex.I * (Real.sqrt ((1 + s) / 2) : ℂ)) := by
    intro i
    simp only [matMulVec, stdVec, mul_zero, add_zero, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  have huRot : ∀ i : Fin 3,
      (starRingEnd ℂ (η ^ 2) * z i + (η ^ 2) ^ 2 * starRingEnd ℂ (z i)) / 2 =
      (r : ℂ) * η * ((M i 0 : ℂ) * (Real.sqrt ((1 - s) / 2) : ℂ)) := by
    intro i
    have hzi : z i = (r : ℂ) * η ^ 3 * matMulVec M (stdVec s) i := congrFun hz i
    rw [hzi]
    simp only [map_mul, map_pow, Complex.conj_ofReal, hconj_std i]
    have hA : starRingEnd ℂ η ^ 2 * ((r : ℂ) * η ^ 3) = (r : ℂ) * η := by
      calc starRingEnd ℂ η ^ 2 * ((r : ℂ) * η ^ 3)
          = (r : ℂ) * η * (starRingEnd ℂ η * η) ^ 2 := by ring
        _ = (r : ℂ) * η := by rw [hηconj, one_pow, mul_one]
    have hB : (η ^ 2) ^ 2 * ((r : ℂ) * starRingEnd ℂ η ^ 3) = (r : ℂ) * η := by
      calc (η ^ 2) ^ 2 * ((r : ℂ) * starRingEnd ℂ η ^ 3)
          = (r : ℂ) * η * (starRingEnd ℂ η * η) ^ 3 := by ring
        _ = (r : ℂ) * η := by rw [hηconj, one_pow, mul_one]
    calc (starRingEnd ℂ η ^ 2 * ((r : ℂ) * η ^ 3 * matMulVec M (stdVec s) i) +
            (η ^ 2) ^ 2 * ((r : ℂ) * starRingEnd ℂ η ^ 3 *
              ((M i 0 : ℂ) * (Real.sqrt ((1 - s) / 2) : ℂ) -
                (M i 1 : ℂ) * (Complex.I * (Real.sqrt ((1 + s) / 2) : ℂ))))) / 2
        = ((r : ℂ) * η * matMulVec M (stdVec s) i +
            (r : ℂ) * η * ((M i 0 : ℂ) * (Real.sqrt ((1 - s) / 2) : ℂ) -
              (M i 1 : ℂ) * (Complex.I * (Real.sqrt ((1 + s) / 2) : ℂ)))) / 2 := by
          rw [← mul_assoc, hA, ← mul_assoc, hB]
      _ = (r : ℂ) * η * ((M i 0 : ℂ) * (Real.sqrt ((1 - s) / 2) : ℂ)) := by
          simp only [matMulVec, stdVec, mul_zero, add_zero]
          ring
  have hvRot : ∀ i : Fin 3,
      (starRingEnd ℂ (η ^ 2) * z i - (η ^ 2) ^ 2 * starRingEnd ℂ (z i)) / (2 * Complex.I) =
      (r : ℂ) * η * ((M i 1 : ℂ) * (Real.sqrt ((1 + s) / 2) : ℂ)) := by
    intro i
    have hzi : z i = (r : ℂ) * η ^ 3 * matMulVec M (stdVec s) i := congrFun hz i
    rw [hzi]
    simp only [map_mul, map_pow, Complex.conj_ofReal, hconj_std i]
    have hA : starRingEnd ℂ η ^ 2 * ((r : ℂ) * η ^ 3) = (r : ℂ) * η := by
      calc starRingEnd ℂ η ^ 2 * ((r : ℂ) * η ^ 3)
          = (r : ℂ) * η * (starRingEnd ℂ η * η) ^ 2 := by ring
        _ = (r : ℂ) * η := by rw [hηconj, one_pow, mul_one]
    have hB : (η ^ 2) ^ 2 * ((r : ℂ) * starRingEnd ℂ η ^ 3) = (r : ℂ) * η := by
      calc (η ^ 2) ^ 2 * ((r : ℂ) * starRingEnd ℂ η ^ 3)
          = (r : ℂ) * η * (starRingEnd ℂ η * η) ^ 3 := by ring
        _ = (r : ℂ) * η := by rw [hηconj, one_pow, mul_one]
    have hnum : starRingEnd ℂ η ^ 2 * ((r : ℂ) * η ^ 3 * matMulVec M (stdVec s) i) -
          (η ^ 2) ^ 2 * ((r : ℂ) * starRingEnd ℂ η ^ 3 *
            ((M i 0 : ℂ) * (Real.sqrt ((1 - s) / 2) : ℂ) -
              (M i 1 : ℂ) * (Complex.I * (Real.sqrt ((1 + s) / 2) : ℂ)))) =
        (2 * Complex.I) * ((r : ℂ) * η * ((M i 1 : ℂ) * (Real.sqrt ((1 + s) / 2) : ℂ))) := by
      rw [← mul_assoc, hA, ← mul_assoc, hB]
      simp only [matMulVec, stdVec, mul_zero, add_zero]
      ring
    rw [hnum, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
  have hcr : ∀ i : Fin 3, (crossR (reV z) (imV z) i : ℂ) =
      ((r ^ 2 * Real.sqrt (1 - s ^ 2) / 2 : ℝ) : ℂ) * (M i 2 : ℂ) := by
    have hcr1 : crossR (reV z) (imV z) =
        crossR (reV (fun i => (r : ℂ) * matMulVec M (stdVec s) i))
               (imV (fun i => (r : ℂ) * matMulVec M (stdVec s) i)) := by
      have hη3 : Complex.normSq (η ^ 3) = 1 := by simp [hηnsq]
      have hz' : z = fun i => η ^ 3 * ((r : ℂ) * matMulVec M (stdVec s) i) := by
        rw [hz]; ext j; ring
      rw [hz']
      exact crossR_smul_unit _ (η ^ 3) hη3
    have hcr2 : crossR (reV (fun i => (r : ℂ) * matMulVec M (stdVec s) i))
        (imV (fun i => (r : ℂ) * matMulVec M (stdVec s) i)) =
        fun i => M i 2 * (r ^ 2 * Real.sqrt (1 - s ^ 2) / 2) := by
      let u0 : R3Vec := fun j => if j = 0 then r * Real.sqrt ((1 - s) / 2) else 0
      let v0 : R3Vec := fun j => if j = 1 then r * Real.sqrt ((1 + s) / 2) else 0
      have hre : reV (fun i => (r : ℂ) * matMulVec M (stdVec s) i) =
          fun i => M i 0 * u0 0 + M i 1 * u0 1 + M i 2 * u0 2 := by
        ext i; simp [reV, matMulVec, stdVec, u0]; ring
      have him : imV (fun i => (r : ℂ) * matMulVec M (stdVec s) i) =
          fun i => M i 0 * v0 0 + M i 1 * v0 1 + M i 2 * v0 2 := by
        ext i; simp [imV, matMulVec, stdVec, v0]; ring
      rw [hre, him, crossR_matMulVec_SO3 hMorth hMdet u0 v0]
      ext i
      simp only [crossR, u0, v0, ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, sub_self,
        sub_zero, zero_add]
      have hsq : Real.sqrt ((1 - s) / 2) * Real.sqrt ((1 + s) / 2) =
          Real.sqrt (1 - s ^ 2) / 2 := by
        rw [← Real.sqrt_mul (by linarith)]
        have h1 : (1 - s) / 2 * ((1 + s) / 2) = (1 - s ^ 2) / 4 := by ring
        rw [h1, Real.sqrt_div (by nlinarith), show Real.sqrt 4 = 2 by norm_num]
      calc M i 2 * (r * Real.sqrt ((1 - s) / 2) * (r * Real.sqrt ((1 + s) / 2)))
          = M i 2 * (r ^ 2 * (Real.sqrt ((1 - s) / 2) * Real.sqrt ((1 + s) / 2))) := by ring
        _ = M i 2 * (r ^ 2 * Real.sqrt (1 - s ^ 2) / 2) := by rw [hsq]; ring
    intro i
    rw [hcr1, hcr2]
    push_cast
    ring
  ext i
  simp only [phiCore, hw_ne, ↓reduceIte, hrad, hs_eq, hζ_eq, ofRealV, huRot i, hvRot i, hcr i]
  rw [← matMulVec_assoc]
  simp only [matMulVec, quatMat, stdVec, Matrix.of_apply, mul_zero, add_zero, rotM, Matrix.head_fin_const, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  set p := Real.sqrt ((1 - s) / 2)
  set q := Real.sqrt ((1 + s) / 2)
  set α := η.re
  set β := η.im
  have hp_pos : 0 < p := Real.sqrt_pos.mpr (by linarith)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr (by linarith)
  have h1ms : Real.sqrt (1 - s) ^ 2 = 1 - s := Real.sq_sqrt (by linarith)
  have hs_sq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0.le
  have h1ps : Real.sqrt (1 + s) ^ 2 = 1 + s := Real.sq_sqrt (by linarith)
  have h1ms2 : Real.sqrt (1 - s ^ 2) = Real.sqrt (1 - s) * Real.sqrt (1 + s) := by
    rw [← Real.sqrt_mul (by linarith)]
    congr 1; ring
  have hq_div_p : Real.sqrt (1 - s ^ 2) * p = (1 - s) * q := by
    rw [h1ms2]
    have hp2 : p = Real.sqrt (1 - s) / Real.sqrt 2 := Real.sqrt_div (by linarith) 2
    have hq2 : q = Real.sqrt (1 + s) / Real.sqrt 2 := Real.sqrt_div (by linarith) 2
    rw [hp2, hq2]
    have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hsq2]
    exact h1ms
  have hp_div_q : Real.sqrt ((1 - s) / (1 + s)) * (1 - s) * q = (1 - s) * p := by
    rw [Real.sqrt_div (by linarith)]
    have hp2 : p = Real.sqrt (1 - s) / Real.sqrt 2 := Real.sqrt_div (by linarith) 2
    have hq2 : q = Real.sqrt (1 + s) / Real.sqrt 2 := Real.sqrt_div (by linarith) 2
    rw [hp2, hq2]
    have hne1 : Real.sqrt (1 + s) ≠ 0 := by positivity
    have hne2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne1, hne2]
  have he3_real : 2 * Real.sqrt s / (r * Real.sqrt (1 + s)) * (r ^ 2 * Real.sqrt (1 - s ^ 2) / 2) =
      r * Real.sqrt s * Real.sqrt (1 - s) := by
    rw [h1ms2]
    have hne1 : Real.sqrt (1 + s) ≠ 0 := by positivity
    field_simp [hr.ne', hne1]
  have hη_add : η ^ 2 + 1 = η * (2 * (α : ℂ)) := by
    have hη_eq : η = (α : ℂ) + Complex.I * (β : ℂ) := by
      simpa [α, β] using (Complex.re_add_im η).symm.trans (by ring)
    have h1 : ((α : ℂ) ^ 2 + (β : ℂ) ^ 2) = 1 := by exact_mod_cast hηre_im
    rw [hη_eq]
    calc ((α : ℂ) + Complex.I * (β : ℂ)) ^ 2 + 1
        = ((α : ℂ) + Complex.I * (β : ℂ)) ^ 2 + ((α : ℂ) ^ 2 + (β : ℂ) ^ 2) := by rw [h1]
      _ = ((α : ℂ) + Complex.I * (β : ℂ)) * (2 * (α : ℂ)) := by
          ring_nf; rw [Complex.I_sq]; ring
  have hη_sub : η ^ 2 - 1 = η * (2 * Complex.I * (β : ℂ)) := by
    have hη_eq : η = (α : ℂ) + Complex.I * (β : ℂ) := by
      simpa [α, β] using (Complex.re_add_im η).symm.trans (by ring)
    have h1 : ((α : ℂ) ^ 2 + (β : ℂ) ^ 2) = 1 := by exact_mod_cast hηre_im
    rw [hη_eq]
    calc ((α : ℂ) + Complex.I * (β : ℂ)) ^ 2 - 1
        = ((α : ℂ) + Complex.I * (β : ℂ)) ^ 2 - ((α : ℂ) ^ 2 + (β : ℂ) ^ 2) := by rw [h1]
      _ = ((α : ℂ) + Complex.I * (β : ℂ)) * (2 * Complex.I * (β : ℂ)) := by
          ring_nf; rw [Complex.I_sq]; ring
  have hM0_coef :
      (((1 - s) * (η ^ 2).re - s : ℝ) : ℂ) * (p : ℂ) +
        Complex.I * ((Real.sqrt (1 - s ^ 2) * (η ^ 2).im : ℝ) : ℂ) * (p : ℂ) =
      ((((Real.sqrt (1 - s) * α) ^ 2 - Real.sqrt s ^ 2 - (-Real.sqrt (1 - s) * β) ^ 2 : ℝ) : ℂ) *
        (p : ℂ) +
      ((-(2 * (Real.sqrt (1 - s) * α) * (-Real.sqrt (1 - s) * β)) : ℝ) : ℂ) *
        (Complex.I * (q : ℂ))) := by
    rw [hζre, hζim]
    have hre_id : (1 - s) * (α ^ 2 - β ^ 2) - s =
        (Real.sqrt (1 - s) * α) ^ 2 - Real.sqrt s ^ 2 - (-Real.sqrt (1 - s) * β) ^ 2 := by
      rw [mul_pow, mul_pow, neg_sq, h1ms, hs_sq]; ring
    have him_id : Real.sqrt (1 - s ^ 2) * (2 * α * β) * p =
        -(2 * (Real.sqrt (1 - s) * α) * (-Real.sqrt (1 - s) * β)) * q := by
      calc Real.sqrt (1 - s ^ 2) * (2 * α * β) * p
          = 2 * α * β * (Real.sqrt (1 - s ^ 2) * p) := by ring
        _ = 2 * α * β * ((1 - s) * q) := by rw [hq_div_p]
        _ = 2 * α * β * (Real.sqrt (1 - s) ^ 2 * q) := by rw [h1ms]
        _ = -(2 * (Real.sqrt (1 - s) * α) * (-Real.sqrt (1 - s) * β)) * q := by ring
    have him_idC : ((Real.sqrt (1 - s ^ 2) * (2 * α * β) : ℝ) : ℂ) * (p : ℂ) =
        ((-(2 * (Real.sqrt (1 - s) * α) * (-Real.sqrt (1 - s) * β)) : ℝ) : ℂ) * (q : ℂ) := by
      exact_mod_cast him_id
    rw [hre_id]
    calc (((Real.sqrt (1 - s) * α) ^ 2 - Real.sqrt s ^ 2 - (-Real.sqrt (1 - s) * β) ^ 2 : ℝ) : ℂ) *
            (p : ℂ) + Complex.I * ((Real.sqrt (1 - s ^ 2) * (2 * α * β) : ℝ) : ℂ) * (p : ℂ)
        = (((Real.sqrt (1 - s) * α) ^ 2 - Real.sqrt s ^ 2 - (-Real.sqrt (1 - s) * β) ^ 2 : ℝ) : ℂ) *
            (p : ℂ) + Complex.I * (((Real.sqrt (1 - s ^ 2) * (2 * α * β) : ℝ) : ℂ) * (p : ℂ)) := by
          ring
      _ = _ := by rw [him_idC]; ring
  have hM1_coef :
      ((-Real.sqrt ((1 - s) / (1 + s)) * (1 - s) * (η ^ 2).im : ℝ) : ℂ) * (q : ℂ) +
        Complex.I * (((1 - s) * (η ^ 2).re + s : ℝ) : ℂ) * (q : ℂ) =
      (((2 * (Real.sqrt (1 - s) * α) * (-Real.sqrt (1 - s) * β) : ℝ) : ℂ) * (p : ℂ) +
      (((Real.sqrt (1 - s) * α) ^ 2 + Real.sqrt s ^ 2 - (-Real.sqrt (1 - s) * β) ^ 2 : ℝ) : ℂ) *
        (Complex.I * (q : ℂ))) := by
    rw [hζre, hζim]
    have hre_id : -Real.sqrt ((1 - s) / (1 + s)) * (1 - s) * (2 * α * β) * q =
        2 * (Real.sqrt (1 - s) * α) * (-Real.sqrt (1 - s) * β) * p := by
      calc -Real.sqrt ((1 - s) / (1 + s)) * (1 - s) * (2 * α * β) * q
          = -(2 * α * β) * (Real.sqrt ((1 - s) / (1 + s)) * (1 - s) * q) := by ring
        _ = -(2 * α * β) * ((1 - s) * p) := by rw [hp_div_q]
        _ = -(2 * α * β) * (Real.sqrt (1 - s) ^ 2 * p) := by rw [h1ms]
        _ = 2 * (Real.sqrt (1 - s) * α) * (-Real.sqrt (1 - s) * β) * p := by ring
    have him_id : (1 - s) * (α ^ 2 - β ^ 2) + s =
        (Real.sqrt (1 - s) * α) ^ 2 + Real.sqrt s ^ 2 - (-Real.sqrt (1 - s) * β) ^ 2 := by
      rw [mul_pow, mul_pow, neg_sq, h1ms, hs_sq]; ring
    have hre_idC : ((-Real.sqrt ((1 - s) / (1 + s)) * (1 - s) * (2 * α * β) : ℝ) : ℂ) * (q : ℂ) =
        ((2 * (Real.sqrt (1 - s) * α) * (-Real.sqrt (1 - s) * β) : ℝ) : ℂ) * (p : ℂ) := by
      exact_mod_cast hre_id
    rw [hre_idC, him_id]
    ring
  have hM2_coef :
      (-(2 * Real.sqrt s / (r * Real.sqrt (1 + s)) : ℝ) : ℂ) *
        ((η ^ 2 + 1) * (p : ℂ) + (η ^ 2 - 1) * (q : ℂ)) *
        ((r ^ 2 * Real.sqrt (1 - s ^ 2) / 2 : ℝ) : ℂ) =
      (r : ℂ) * η *
        (((-(2 * (Real.sqrt (1 - s) * α) * Real.sqrt s) : ℝ) : ℂ) * (p : ℂ) +
        ((2 * Real.sqrt s * (-Real.sqrt (1 - s) * β) : ℝ) : ℂ) * (Complex.I * (q : ℂ))) := by
    rw [hη_add, hη_sub]
    have he3C : ((2 * Real.sqrt s / (r * Real.sqrt (1 + s)) : ℝ) : ℂ) *
        ((r ^ 2 * Real.sqrt (1 - s ^ 2) / 2 : ℝ) : ℂ) =
        ((r * Real.sqrt s * Real.sqrt (1 - s) : ℝ) : ℂ) := by
      exact_mod_cast he3_real
    calc (-(2 * Real.sqrt s / (r * Real.sqrt (1 + s)) : ℝ) : ℂ) *
          (η * (2 * (α : ℂ)) * (p : ℂ) + η * (2 * Complex.I * (β : ℂ)) * (q : ℂ)) *
          ((r ^ 2 * Real.sqrt (1 - s ^ 2) / 2 : ℝ) : ℂ)
        = -(((2 * Real.sqrt s / (r * Real.sqrt (1 + s)) : ℝ) : ℂ) *
            ((r ^ 2 * Real.sqrt (1 - s ^ 2) / 2 : ℝ) : ℂ)) *
          (η * (2 * (α : ℂ) * (p : ℂ) + 2 * Complex.I * (β : ℂ) * (q : ℂ))) := by
            push_cast; ring
      _ = -((r * Real.sqrt s * Real.sqrt (1 - s) : ℝ) : ℂ) *
          (η * (2 * (α : ℂ) * (p : ℂ) + 2 * Complex.I * (β : ℂ) * (q : ℂ))) := by rw [he3C]
      _ = _ := by push_cast; ring
  calc
    ((((1 - s) * (η ^ 2).re - s : ℝ) : ℂ) +
        Complex.I * ((Real.sqrt (1 - s ^ 2) * (η ^ 2).im : ℝ) : ℂ)) *
        ((r : ℂ) * η * ((M i 0 : ℂ) * (p : ℂ))) +
      (((-Real.sqrt ((1 - s) / (1 + s)) * (1 - s) * (η ^ 2).im : ℝ) : ℂ) +
        Complex.I * (((1 - s) * (η ^ 2).re + s : ℝ) : ℂ)) *
        ((r : ℂ) * η * ((M i 1 : ℂ) * (q : ℂ))) +
      (-(2 * Real.sqrt s / (r * Real.sqrt (1 + s)) : ℝ) : ℂ) *
        ((η ^ 2 + 1) * (p : ℂ) + (η ^ 2 - 1) * (q : ℂ)) *
        (((r ^ 2 * Real.sqrt (1 - s ^ 2) / 2 : ℝ) : ℂ) * (M i 2 : ℂ))
      = (r : ℂ) * η * (M i 0 : ℂ) *
          ((((1 - s) * (η ^ 2).re - s : ℝ) : ℂ) * (p : ℂ) +
            Complex.I * ((Real.sqrt (1 - s ^ 2) * (η ^ 2).im : ℝ) : ℂ) * (p : ℂ)) +
        (r : ℂ) * η * (M i 1 : ℂ) *
          (((-Real.sqrt ((1 - s) / (1 + s)) * (1 - s) * (η ^ 2).im : ℝ) : ℂ) * (q : ℂ) +
            Complex.I * (((1 - s) * (η ^ 2).re + s : ℝ) : ℂ) * (q : ℂ)) +
        (M i 2 : ℂ) *
          ((-(2 * Real.sqrt s / (r * Real.sqrt (1 + s)) : ℝ) : ℂ) *
            ((η ^ 2 + 1) * (p : ℂ) + (η ^ 2 - 1) * (q : ℂ)) *
            ((r ^ 2 * Real.sqrt (1 - s ^ 2) / 2 : ℝ) : ℂ)) := by ring
    _ = _ := by
      rw [hM0_coef, hM1_coef, hM2_coef]
      ring

private lemma psiZ_eq_frame_formula {y : C3} {r s : ℝ} {η : ℂ}
    {N : Matrix (Fin 3) (Fin 3) ℝ}
    (hr : 0 < r) (hs0 : 0 < s) (hs1 : s < 1)
    (hη : ‖η‖ = 1) (hNorth : Nᵀ * N = 1) (hNdet : N.det = 1)
    (hy : y = fun i => (r : ℂ) * η * matMulVec N (stdVec s) i) :
    (psiZ y = fun i => (r : ℂ) * η ^ 3 * matMulVec (N * (quatMat s η.re η.im)ᵀ) (stdVec s) i) ∧
    psiW y = ((r ^ 2 * s) ^ ((1 : ℝ) / 3) : ℝ) * η ^ 2 := by
  have hηnsq : Complex.normSq η = 1 := by rw [Complex.normSq_eq_norm_sq, hη, one_pow]
  have hηre_im : η.re ^ 2 + η.im ^ 2 = 1 := by
    have := hηnsq; rw [Complex.normSq_apply] at this; nlinarith
  have hηconj : starRingEnd ℂ η * η = 1 := by
    rw [mul_comm, Complex.mul_conj, hηnsq, Complex.ofReal_one]
  have hy_normSq : normSqC y = r ^ 2 := by
    rw [hy]
    have h2 : normSqC (fun i => (r : ℂ) * η * matMulVec N (stdVec s) i) =
        r ^ 2 * normSqC (matMulVec N (stdVec s)) := by
      simp only [normSqC, map_mul, Complex.normSq_ofReal, hηnsq, mul_one]
      ring
    rw [h2, normSqC_matMulVec_orth hNorth, normSqC_stdVec hs0.le hs1.le, mul_one]
  have hy_dot : dotC y y = -((r ^ 2 * s : ℝ) : ℂ) * η ^ 2 := by
    rw [hy]
    have h1 : dotC (fun i => (r : ℂ) * η * matMulVec N (stdVec s) i)
        (fun i => (r : ℂ) * η * matMulVec N (stdVec s) i) =
        ((r : ℂ) * η) ^ 2 * dotC (matMulVec N (stdVec s)) (matMulVec N (stdVec s)) := by
      simp only [dotC]; ring
    rw [h1, dotC_matMulVec_orth hNorth, dotC_stdVec hs0.le hs1.le]
    push_cast; ring
  have hyy_norm : ‖dotC y y‖ = r ^ 2 * s := by
    rw [hy_dot, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_pow, hη, one_pow, mul_one]
  have hyy_ne : dotC y y ≠ 0 := by
    rw [← norm_pos_iff, hyy_norm]; positivity
  have hrad : radC y = r := by rw [radC, hy_normSq, Real.sqrt_sq hr.le]
  have hs_eq : ‖dotC y y‖ / normSqC y = s := by
    rw [hyy_norm, hy_normSq, mul_div_cancel_left₀ s (pow_ne_zero 2 hr.ne')]
  have hζ_eq : -(dotC y y / (‖dotC y y‖ : ℂ)) = η ^ 2 := by
    rw [hyy_norm, hy_dot]
    have hne : ((r ^ 2 * s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : r ^ 2 * s ≠ 0)
    field_simp [hne]
  have hpsiW : psiW y = ((r ^ 2 * s) ^ ((1 : ℝ) / 3) : ℝ) * η ^ 2 := by
    simp only [psiW, hyy_ne, ↓reduceIte, cbrtR]
    calc -(((‖dotC y y‖ : ℝ) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) * (dotC y y / (‖dotC y y‖ : ℂ))
        = (((‖dotC y y‖ : ℝ) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) * (-(dotC y y / (‖dotC y y‖ : ℂ))) := by
          ring
      _ = (((r ^ 2 * s) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) * η ^ 2 := by
          rw [hζ_eq, hyy_norm]
  refine ⟨?_, hpsiW⟩
  have hζre : (η ^ 2).re = η.re ^ 2 - η.im ^ 2 := by simp [sq, Complex.mul_re]
  have hζim : (η ^ 2).im = 2 * η.re * η.im := by simp [sq, Complex.mul_im]; ring
  have hconj_std : ∀ i : Fin 3, starRingEnd ℂ (matMulVec N (stdVec s) i) =
      (N i 0 : ℂ) * (Real.sqrt ((1 - s) / 2) : ℂ) -
      (N i 1 : ℂ) * (Complex.I * (Real.sqrt ((1 + s) / 2) : ℂ)) := by
    intro i
    simp only [matMulVec, stdVec, mul_zero, add_zero, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  have haRot : ∀ i : Fin 3,
      (η ^ 2 * y i + (η ^ 2) ^ 2 * starRingEnd ℂ (y i)) / 2 =
      (r : ℂ) * η ^ 3 * ((N i 0 : ℂ) * (Real.sqrt ((1 - s) / 2) : ℂ)) := by
    intro i
    have hyi : y i = (r : ℂ) * η * matMulVec N (stdVec s) i := congrFun hy i
    rw [hyi, map_mul, map_mul, Complex.conj_ofReal, hconj_std i]
    have hB : (η ^ 2) ^ 2 * ((r : ℂ) * starRingEnd ℂ η) = (r : ℂ) * η ^ 3 := by
      calc (η ^ 2) ^ 2 * ((r : ℂ) * starRingEnd ℂ η)
          = (r : ℂ) * η ^ 3 * (starRingEnd ℂ η * η) := by ring
        _ = (r : ℂ) * η ^ 3 := by rw [hηconj, mul_one]
    calc (η ^ 2 * ((r : ℂ) * η * matMulVec N (stdVec s) i) +
            (η ^ 2) ^ 2 * ((r : ℂ) * starRingEnd ℂ η *
              ((N i 0 : ℂ) * (Real.sqrt ((1 - s) / 2) : ℂ) -
                (N i 1 : ℂ) * (Complex.I * (Real.sqrt ((1 + s) / 2) : ℂ))))) / 2
        = ((r : ℂ) * η ^ 3 * matMulVec N (stdVec s) i +
            (r : ℂ) * η ^ 3 * ((N i 0 : ℂ) * (Real.sqrt ((1 - s) / 2) : ℂ) -
              (N i 1 : ℂ) * (Complex.I * (Real.sqrt ((1 + s) / 2) : ℂ)))) / 2 := by
          rw [← mul_assoc ((η ^ 2) ^ 2), hB]; ring_nf
      _ = (r : ℂ) * η ^ 3 * ((N i 0 : ℂ) * (Real.sqrt ((1 - s) / 2) : ℂ)) := by
          simp only [matMulVec, stdVec, mul_zero, add_zero]
          ring
  have hbRot : ∀ i : Fin 3,
      (η ^ 2 * y i - (η ^ 2) ^ 2 * starRingEnd ℂ (y i)) / (2 * Complex.I) =
      (r : ℂ) * η ^ 3 * ((N i 1 : ℂ) * (Real.sqrt ((1 + s) / 2) : ℂ)) := by
    intro i
    have hyi : y i = (r : ℂ) * η * matMulVec N (stdVec s) i := congrFun hy i
    rw [hyi, map_mul, map_mul, Complex.conj_ofReal, hconj_std i]
    have hB : (η ^ 2) ^ 2 * ((r : ℂ) * starRingEnd ℂ η) = (r : ℂ) * η ^ 3 := by
      calc (η ^ 2) ^ 2 * ((r : ℂ) * starRingEnd ℂ η)
          = (r : ℂ) * η ^ 3 * (starRingEnd ℂ η * η) := by ring
        _ = (r : ℂ) * η ^ 3 := by rw [hηconj, mul_one]
    have hnum : η ^ 2 * ((r : ℂ) * η * matMulVec N (stdVec s) i) -
          (η ^ 2) ^ 2 * ((r : ℂ) * starRingEnd ℂ η *
            ((N i 0 : ℂ) * (Real.sqrt ((1 - s) / 2) : ℂ) -
              (N i 1 : ℂ) * (Complex.I * (Real.sqrt ((1 + s) / 2) : ℂ)))) =
        (2 * Complex.I) * ((r : ℂ) * η ^ 3 * ((N i 1 : ℂ) * (Real.sqrt ((1 + s) / 2) : ℂ))) := by
      rw [← mul_assoc ((η ^ 2) ^ 2), hB]
      simp only [matMulVec, stdVec, mul_zero, add_zero]
      ring
    rw [hnum, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
  have hcr : ∀ i : Fin 3, (crossR (reV y) (imV y) i : ℂ) =
      ((r ^ 2 * Real.sqrt (1 - s ^ 2) / 2 : ℝ) : ℂ) * (N i 2 : ℂ) := by
    have hcr1 : crossR (reV y) (imV y) =
        crossR (reV (fun i => (r : ℂ) * matMulVec N (stdVec s) i))
               (imV (fun i => (r : ℂ) * matMulVec N (stdVec s) i)) := by
      have hy' : y = fun i => η * ((r : ℂ) * matMulVec N (stdVec s) i) := by
        rw [hy]; ext j; ring
      rw [hy']
      exact crossR_smul_unit _ η hηnsq
    have hcr2 : crossR (reV (fun i => (r : ℂ) * matMulVec N (stdVec s) i))
        (imV (fun i => (r : ℂ) * matMulVec N (stdVec s) i)) =
        fun i => N i 2 * (r ^ 2 * Real.sqrt (1 - s ^ 2) / 2) := by
      let u0 : R3Vec := fun j => if j = 0 then r * Real.sqrt ((1 - s) / 2) else 0
      let v0 : R3Vec := fun j => if j = 1 then r * Real.sqrt ((1 + s) / 2) else 0
      have hre : reV (fun i => (r : ℂ) * matMulVec N (stdVec s) i) =
          fun i => N i 0 * u0 0 + N i 1 * u0 1 + N i 2 * u0 2 := by
        ext i; simp [reV, matMulVec, stdVec, u0]; ring
      have him : imV (fun i => (r : ℂ) * matMulVec N (stdVec s) i) =
          fun i => N i 0 * v0 0 + N i 1 * v0 1 + N i 2 * v0 2 := by
        ext i; simp [imV, matMulVec, stdVec, v0]; ring
      rw [hre, him, crossR_matMulVec_SO3 hNorth hNdet u0 v0]
      ext i
      simp only [crossR, u0, v0, ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, sub_self,
        sub_zero, zero_add]
      have hsq : Real.sqrt ((1 - s) / 2) * Real.sqrt ((1 + s) / 2) =
          Real.sqrt (1 - s ^ 2) / 2 := by
        rw [← Real.sqrt_mul (by linarith)]
        have h1 : (1 - s) / 2 * ((1 + s) / 2) = (1 - s ^ 2) / 4 := by ring
        rw [h1, Real.sqrt_div (by nlinarith), show Real.sqrt 4 = 2 by norm_num]
      calc N i 2 * (r * Real.sqrt ((1 - s) / 2) * (r * Real.sqrt ((1 + s) / 2)))
          = N i 2 * (r ^ 2 * (Real.sqrt ((1 - s) / 2) * Real.sqrt ((1 + s) / 2))) := by ring
        _ = N i 2 * (r ^ 2 * Real.sqrt (1 - s ^ 2) / 2) := by rw [hsq]; ring
    intro i
    rw [hcr1, hcr2]
    push_cast
    ring
  ext i
  simp only [psiZ, hyy_ne, ↓reduceIte, hrad, hs_eq, hζ_eq, ofRealV, haRot i, hbRot i, hcr i]
  rw [← matMulVec_assoc]
  simp only [matMulVec, Matrix.transpose_apply, quatMat, stdVec, Matrix.of_apply, mul_zero, add_zero, rotM, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  set p := Real.sqrt ((1 - s) / 2)
  set q := Real.sqrt ((1 + s) / 2)
  set α := η.re
  set β := η.im
  have h1ms : Real.sqrt (1 - s) ^ 2 = 1 - s := Real.sq_sqrt (by linarith)
  have hs_sq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0.le
  have h1ms2 : Real.sqrt (1 - s ^ 2) = Real.sqrt (1 - s) * Real.sqrt (1 + s) := by
    rw [← Real.sqrt_mul (by linarith)]
    congr 1; ring
  have hq_div_p : Real.sqrt (1 - s ^ 2) * p = (1 - s) * q := by
    rw [h1ms2]
    have hp2 : p = Real.sqrt (1 - s) / Real.sqrt 2 := Real.sqrt_div (by linarith) 2
    have hq2 : q = Real.sqrt (1 + s) / Real.sqrt 2 := Real.sqrt_div (by linarith) 2
    rw [hp2, hq2]
    have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hsq2]
    exact h1ms
  have hp_div_q : Real.sqrt ((1 - s) / (1 + s)) * (1 - s) * q = (1 - s) * p := by
    rw [Real.sqrt_div (by linarith)]
    have hp2 : p = Real.sqrt (1 - s) / Real.sqrt 2 := Real.sqrt_div (by linarith) 2
    have hq2 : q = Real.sqrt (1 + s) / Real.sqrt 2 := Real.sqrt_div (by linarith) 2
    rw [hp2, hq2]
    have hne1 : Real.sqrt (1 + s) ≠ 0 := by positivity
    have hne2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne1, hne2]
  have he3_real : 2 * Real.sqrt s / (r * Real.sqrt (1 + s)) * (r ^ 2 * Real.sqrt (1 - s ^ 2) / 2) =
      r * Real.sqrt s * Real.sqrt (1 - s) := by
    rw [h1ms2]
    have hne1 : Real.sqrt (1 + s) ≠ 0 := by positivity
    field_simp [hr.ne', hne1]
  have hη_add : (η ^ 2) ^ 2 + η ^ 2 = η ^ 3 * (2 * (α : ℂ)) := by
    have hη_eq : η = (α : ℂ) + Complex.I * (β : ℂ) := by
      simpa [α, β] using (Complex.re_add_im η).symm.trans (by ring)
    have h1 : ((α : ℂ) ^ 2 + (β : ℂ) ^ 2) = 1 := by exact_mod_cast hηre_im
    calc (η ^ 2) ^ 2 + η ^ 2 = η ^ 2 * (η ^ 2 + 1) := by ring
      _ = η ^ 2 * (η * (2 * (α : ℂ))) := by
          congr 1
          rw [hη_eq]
          calc ((α : ℂ) + Complex.I * (β : ℂ)) ^ 2 + 1
              = ((α : ℂ) + Complex.I * (β : ℂ)) ^ 2 + ((α : ℂ) ^ 2 + (β : ℂ) ^ 2) := by rw [h1]
            _ = ((α : ℂ) + Complex.I * (β : ℂ)) * (2 * (α : ℂ)) := by
                ring_nf; rw [Complex.I_sq]; ring
      _ = η ^ 3 * (2 * (α : ℂ)) := by ring
  have hη_sub : (η ^ 2) ^ 2 - η ^ 2 = η ^ 3 * (2 * Complex.I * (β : ℂ)) := by
    have hη_eq : η = (α : ℂ) + Complex.I * (β : ℂ) := by
      simpa [α, β] using (Complex.re_add_im η).symm.trans (by ring)
    have h1 : ((α : ℂ) ^ 2 + (β : ℂ) ^ 2) = 1 := by exact_mod_cast hηre_im
    calc (η ^ 2) ^ 2 - η ^ 2 = η ^ 2 * (η ^ 2 - 1) := by ring
      _ = η ^ 2 * (η * (2 * Complex.I * (β : ℂ))) := by
          congr 1
          rw [hη_eq]
          calc ((α : ℂ) + Complex.I * (β : ℂ)) ^ 2 - 1
              = ((α : ℂ) + Complex.I * (β : ℂ)) ^ 2 - ((α : ℂ) ^ 2 + (β : ℂ) ^ 2) := by rw [h1]
            _ = ((α : ℂ) + Complex.I * (β : ℂ)) * (2 * Complex.I * (β : ℂ)) := by
                ring_nf; rw [Complex.I_sq]; ring
      _ = η ^ 3 * (2 * Complex.I * (β : ℂ)) := by ring
  have hN0_coef :
      (((1 - s) * (η ^ 2).re - s : ℝ) : ℂ) * (p : ℂ) -
        Complex.I * ((Real.sqrt (1 - s ^ 2) * (η ^ 2).im : ℝ) : ℂ) * (p : ℂ) =
      ((((Real.sqrt (1 - s) * α) ^ 2 - Real.sqrt s ^ 2 - (-Real.sqrt (1 - s) * β) ^ 2 : ℝ) : ℂ) *
        (p : ℂ) +
      ((2 * (Real.sqrt (1 - s) * α) * (-Real.sqrt (1 - s) * β) : ℝ) : ℂ) *
        (Complex.I * (q : ℂ))) := by
    rw [hζre, hζim]
    have hre_id : (1 - s) * (α ^ 2 - β ^ 2) - s =
        (Real.sqrt (1 - s) * α) ^ 2 - Real.sqrt s ^ 2 - (-Real.sqrt (1 - s) * β) ^ 2 := by
      rw [mul_pow, mul_pow, neg_sq, h1ms, hs_sq]; ring
    have him_id : -(Real.sqrt (1 - s ^ 2) * (2 * α * β) * p) =
        2 * (Real.sqrt (1 - s) * α) * (-Real.sqrt (1 - s) * β) * q := by
      calc -(Real.sqrt (1 - s ^ 2) * (2 * α * β) * p)
          = -(2 * α * β) * (Real.sqrt (1 - s ^ 2) * p) := by ring
        _ = -(2 * α * β) * ((1 - s) * q) := by rw [hq_div_p]
        _ = -(2 * α * β) * (Real.sqrt (1 - s) ^ 2 * q) := by rw [h1ms]
        _ = 2 * (Real.sqrt (1 - s) * α) * (-Real.sqrt (1 - s) * β) * q := by ring
    have him_idC : -(((Real.sqrt (1 - s ^ 2) * (2 * α * β) : ℝ) : ℂ) * (p : ℂ)) =
        ((2 * (Real.sqrt (1 - s) * α) * (-Real.sqrt (1 - s) * β) : ℝ) : ℂ) * (q : ℂ) := by
      exact_mod_cast him_id
    rw [hre_id]
    calc (((Real.sqrt (1 - s) * α) ^ 2 - Real.sqrt s ^ 2 - (-Real.sqrt (1 - s) * β) ^ 2 : ℝ) : ℂ) *
            (p : ℂ) - Complex.I * ((Real.sqrt (1 - s ^ 2) * (2 * α * β) : ℝ) : ℂ) * (p : ℂ)
        = (((Real.sqrt (1 - s) * α) ^ 2 - Real.sqrt s ^ 2 - (-Real.sqrt (1 - s) * β) ^ 2 : ℝ) : ℂ) *
            (p : ℂ) + Complex.I * (-(((Real.sqrt (1 - s ^ 2) * (2 * α * β) : ℝ) : ℂ) * (p : ℂ))) := by
          ring
      _ = _ := by rw [him_idC]; ring
  have hN1_coef :
      ((Real.sqrt ((1 - s) / (1 + s)) * (1 - s) * (η ^ 2).im : ℝ) : ℂ) * (q : ℂ) +
        Complex.I * (((1 - s) * (η ^ 2).re + s : ℝ) : ℂ) * (q : ℂ) =
      (((-(2 * (Real.sqrt (1 - s) * α) * (-Real.sqrt (1 - s) * β)) : ℝ) : ℂ) * (p : ℂ) +
      (((Real.sqrt (1 - s) * α) ^ 2 + Real.sqrt s ^ 2 - (-Real.sqrt (1 - s) * β) ^ 2 : ℝ) : ℂ) *
        (Complex.I * (q : ℂ))) := by
    rw [hζre, hζim]
    have hre_id : Real.sqrt ((1 - s) / (1 + s)) * (1 - s) * (2 * α * β) * q =
        -(2 * (Real.sqrt (1 - s) * α) * (-Real.sqrt (1 - s) * β)) * p := by
      calc Real.sqrt ((1 - s) / (1 + s)) * (1 - s) * (2 * α * β) * q
          = (2 * α * β) * (Real.sqrt ((1 - s) / (1 + s)) * (1 - s) * q) := by ring
        _ = (2 * α * β) * ((1 - s) * p) := by rw [hp_div_q]
        _ = (2 * α * β) * (Real.sqrt (1 - s) ^ 2 * p) := by rw [h1ms]
        _ = -(2 * (Real.sqrt (1 - s) * α) * (-Real.sqrt (1 - s) * β)) * p := by ring
    have him_id : (1 - s) * (α ^ 2 - β ^ 2) + s =
        (Real.sqrt (1 - s) * α) ^ 2 + Real.sqrt s ^ 2 - (-Real.sqrt (1 - s) * β) ^ 2 := by
      rw [mul_pow, mul_pow, neg_sq, h1ms, hs_sq]; ring
    have hre_idC : ((Real.sqrt ((1 - s) / (1 + s)) * (1 - s) * (2 * α * β) : ℝ) : ℂ) * (q : ℂ) =
        ((-(2 * (Real.sqrt (1 - s) * α) * (-Real.sqrt (1 - s) * β)) : ℝ) : ℂ) * (p : ℂ) := by
      exact_mod_cast hre_id
    rw [hre_idC, him_id]
    ring
  have hN2_coef :
      ((2 * Real.sqrt s / (r * Real.sqrt (1 + s)) : ℝ) : ℂ) *
        (((η ^ 2) ^ 2 + η ^ 2) * (p : ℂ) - ((η ^ 2) ^ 2 - η ^ 2) * (q : ℂ)) *
        ((r ^ 2 * Real.sqrt (1 - s ^ 2) / 2 : ℝ) : ℂ) =
      (r : ℂ) * η ^ 3 *
        (((2 * (Real.sqrt (1 - s) * α) * Real.sqrt s : ℝ) : ℂ) * (p : ℂ) +
        ((2 * Real.sqrt s * (-Real.sqrt (1 - s) * β) : ℝ) : ℂ) * (Complex.I * (q : ℂ))) := by
    rw [hη_add, hη_sub]
    have he3C : ((2 * Real.sqrt s / (r * Real.sqrt (1 + s)) : ℝ) : ℂ) *
        ((r ^ 2 * Real.sqrt (1 - s ^ 2) / 2 : ℝ) : ℂ) =
        ((r * Real.sqrt s * Real.sqrt (1 - s) : ℝ) : ℂ) := by
      exact_mod_cast he3_real
    calc ((2 * Real.sqrt s / (r * Real.sqrt (1 + s)) : ℝ) : ℂ) *
          (η ^ 3 * (2 * (α : ℂ)) * (p : ℂ) - η ^ 3 * (2 * Complex.I * (β : ℂ)) * (q : ℂ)) *
          ((r ^ 2 * Real.sqrt (1 - s ^ 2) / 2 : ℝ) : ℂ)
        = (((2 * Real.sqrt s / (r * Real.sqrt (1 + s)) : ℝ) : ℂ) *
            ((r ^ 2 * Real.sqrt (1 - s ^ 2) / 2 : ℝ) : ℂ)) *
          (η ^ 3 * (2 * (α : ℂ) * (p : ℂ) - 2 * Complex.I * (β : ℂ) * (q : ℂ))) := by ring
      _ = ((r * Real.sqrt s * Real.sqrt (1 - s) : ℝ) : ℂ) *
          (η ^ 3 * (2 * (α : ℂ) * (p : ℂ) - 2 * Complex.I * (β : ℂ) * (q : ℂ))) := by rw [he3C]
      _ = _ := by push_cast; ring
  calc
    ((((1 - s) * (η ^ 2).re - s : ℝ) : ℂ) -
        Complex.I * ((Real.sqrt (1 - s ^ 2) * (η ^ 2).im : ℝ) : ℂ)) *
        ((r : ℂ) * η ^ 3 * ((N i 0 : ℂ) * (p : ℂ))) +
      (((Real.sqrt ((1 - s) / (1 + s)) * (1 - s) * (η ^ 2).im : ℝ) : ℂ) +
        Complex.I * (((1 - s) * (η ^ 2).re + s : ℝ) : ℂ)) *
        ((r : ℂ) * η ^ 3 * ((N i 1 : ℂ) * (q : ℂ))) +
      ((2 * Real.sqrt s / (r * Real.sqrt (1 + s)) : ℝ) : ℂ) *
        (((η ^ 2) ^ 2 + η ^ 2) * (p : ℂ) - ((η ^ 2) ^ 2 - η ^ 2) * (q : ℂ)) *
        (((r ^ 2 * Real.sqrt (1 - s ^ 2) / 2 : ℝ) : ℂ) * (N i 2 : ℂ))
      = (r : ℂ) * η ^ 3 * (N i 0 : ℂ) *
          ((((1 - s) * (η ^ 2).re - s : ℝ) : ℂ) * (p : ℂ) -
            Complex.I * ((Real.sqrt (1 - s ^ 2) * (η ^ 2).im : ℝ) : ℂ) * (p : ℂ)) +
        (r : ℂ) * η ^ 3 * (N i 1 : ℂ) *
          (((Real.sqrt ((1 - s) / (1 + s)) * (1 - s) * (η ^ 2).im : ℝ) : ℂ) * (q : ℂ) +
            Complex.I * (((1 - s) * (η ^ 2).re + s : ℝ) : ℂ) * (q : ℂ)) +
        (N i 2 : ℂ) *
          (((2 * Real.sqrt s / (r * Real.sqrt (1 + s)) : ℝ) : ℂ) *
            (((η ^ 2) ^ 2 + η ^ 2) * (p : ℂ) - ((η ^ 2) ^ 2 - η ^ 2) * (q : ℂ)) *
            ((r ^ 2 * Real.sqrt (1 - s ^ 2) / 2 : ℝ) : ℂ)) := by ring
    _ = _ := by
      rw [hN0_coef, hN1_coef, hN2_coef]
      ring

private lemma s_eq_one_conj {z : C3} {μ : ℂ} (hμ : ‖μ‖ = 1)
    (hdot : dotC z z = -((normSqC z : ℝ) : ℂ) * μ ^ 2) :
    (∀ i : Fin 3, starRingEnd ℂ (z i) = -starRingEnd ℂ (μ ^ 2) * z i) ∧
    crossR (reV z) (imV z) = 0 := by
  have hμnsq : Complex.normSq μ = 1 := by rw [Complex.normSq_eq_norm_sq, hμ, one_pow]
  have hμconj : starRingEnd ℂ μ * μ = 1 := by
    rw [mul_comm, Complex.mul_conj, hμnsq, Complex.ofReal_one]
  have hcr : crossR (reV z) (imV z) = 0 := by
    have hnorm := normSq_dotC_add_four_cross z
    have hdnorm : Complex.normSq (dotC z z) = normSqC z ^ 2 := by
      rw [hdot, map_mul, Complex.normSq_neg, Complex.normSq_ofReal, map_pow, hμnsq, one_pow,
        mul_one, sq]
    have hcr0 : normSqR (crossR (reV z) (imV z)) = 0 := by linarith
    simp only [normSqR, dotR] at hcr0
    ext i
    fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (crossR (reV z) (imV z) 0),
      sq_nonneg (crossR (reV z) (imV z) 1), sq_nonneg (crossR (reV z) (imV z) 2)]
  refine ⟨?_, hcr⟩
  let zt : C3 := fun i => starRingEnd ℂ μ * z i
  have hzt_norm : normSqC zt = normSqC z := by
    have hconj : Complex.normSq (starRingEnd ℂ μ) = 1 := by simp [hμnsq]
    exact normSqC_smul_unit z (starRingEnd ℂ μ) hconj
  have hzt_dot : dotC zt zt = -((normSqC z : ℝ) : ℂ) := by
    have h1 : dotC zt zt = (starRingEnd ℂ μ) ^ 2 * dotC z z := by simp only [dotC, zt]; ring
    rw [h1, hdot]
    calc (starRingEnd ℂ μ) ^ 2 * (-((normSqC z : ℝ) : ℂ) * μ ^ 2)
        = -((normSqC z : ℝ) : ℂ) * (starRingEnd ℂ μ * μ) ^ 2 := by ring
      _ = -((normSqC z : ℝ) : ℂ) := by rw [hμconj, one_pow, mul_one]
  have hre0 : ∀ i : Fin 3, (zt i).re = 0 := by
    have hre := congrArg Complex.re hzt_dot
    simp only [dotC, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re] at hre
    have hzt_norm' : (zt 0).re * (zt 0).re + (zt 0).im * (zt 0).im +
        ((zt 1).re * (zt 1).re + (zt 1).im * (zt 1).im) +
        ((zt 2).re * (zt 2).re + (zt 2).im * (zt 2).im) = normSqC z := by
      simpa [normSqC, Complex.normSq_apply] using hzt_norm
    intro i
    fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (zt 0).re, sq_nonneg (zt 1).re, sq_nonneg (zt 2).re]
  intro i
  have hzt_conj : starRingEnd ℂ (zt i) = -zt i := by
    apply Complex.ext
    · simp [hre0 i]
    · simp
  simp only [zt, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] at hzt_conj
  have h2 := congrArg (fun c => starRingEnd ℂ μ * c) hzt_conj
  calc starRingEnd ℂ (z i) = (starRingEnd ℂ μ * μ) * starRingEnd ℂ (z i) := by
        rw [hμconj, one_mul]
    _ = starRingEnd ℂ μ * (μ * starRingEnd ℂ (z i)) := mul_assoc _ _ _
    _ = starRingEnd ℂ μ * -(starRingEnd ℂ μ * z i) := h2
    _ = -starRingEnd ℂ (μ ^ 2) * z i := by rw [map_pow]; ring

private lemma phiCore_s_eq_one {z : C3} {w : ℂ} (hw : w ≠ 0)
    (hdot : dotC z z + w ^ 3 = 0) (hs : ‖w‖ ^ 3 = normSqC z) :
    phiCore z w = fun i => starRingEnd ℂ (w / (‖w‖ : ℂ)) * z i := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hnsq_pos : 0 < normSqC z := by rw [← hs]; positivity
  set ζ : ℂ := w / (‖w‖ : ℂ)
  have hζ_norm : ‖ζ‖ = 1 := by
    simp only [ζ, norm_div, Complex.norm_real, Real.norm_of_nonneg hw_pos.le,
      div_self hw_pos.ne']
  have hζnsq : Complex.normSq ζ = 1 := by rw [Complex.normSq_eq_norm_sq, hζ_norm, one_pow]
  have hζconj : starRingEnd ℂ ζ * ζ = 1 := by
    rw [mul_comm, Complex.mul_conj, hζnsq, Complex.ofReal_one]
  obtain ⟨η, hηsq, hηnorm⟩ := exists_unit_sqrt ζ hζ_norm
  have hdot' : dotC z z = -((normSqC z : ℝ) : ℂ) * (η ^ 3) ^ 2 := by
    have h1 : dotC z z = -w ^ 3 := eq_neg_of_add_eq_zero_left hdot
    have hw_eq : w = (‖w‖ : ℂ) * ζ := by
      dsimp [ζ]; field_simp [show (‖w‖ : ℂ) ≠ 0 by exact_mod_cast hw_pos.ne']
    rw [h1, hw_eq, mul_pow, ← hηsq, ← Complex.ofReal_pow, hs]
    ring
  have hη3_norm : ‖η ^ 3‖ = 1 := by rw [norm_pow, hηnorm, one_pow]
  obtain ⟨hconj, hcr⟩ := s_eq_one_conj hη3_norm hdot'
  have hs1 : ‖w‖ ^ 3 / normSqC z = 1 := by rw [hs, div_self hnsq_pos.ne']
  ext i
  simp only [phiCore, hw, ↓reduceIte, hs1, hcr, ofRealV, Pi.zero_apply, Complex.ofReal_zero,
    mul_zero, add_zero, sub_self, one_pow, zero_mul, zero_div, Real.sqrt_zero, zero_sub, zero_add]
  have hci : starRingEnd ℂ (z i) = -starRingEnd ℂ (ζ ^ 3) * z i := by
    have := hconj i
    have hpow : (η ^ 3) ^ 2 = ζ ^ 3 := by rw [← hηsq]; ring
    rwa [hpow] at this
  have hsimp : (-1 : ℂ) * ((starRingEnd ℂ ζ * z i + ζ ^ 2 * starRingEnd ℂ (z i)) / 2) +
      Complex.I * ((starRingEnd ℂ ζ * z i - ζ ^ 2 * starRingEnd ℂ (z i)) / (2 * Complex.I)) =
      -ζ ^ 2 * starRingEnd ℂ (z i) := by
    field_simp [Complex.I_ne_zero]
    ring
  rw [show w / (‖w‖ : ℂ) = ζ from rfl]
  calc _
      = (-1 : ℂ) * ((starRingEnd ℂ ζ * z i + ζ ^ 2 * starRingEnd ℂ (z i)) / 2) +
        Complex.I * ((starRingEnd ℂ ζ * z i - ζ ^ 2 * starRingEnd ℂ (z i)) / (2 * Complex.I)) := by
          push_cast; ring
    _ = -ζ ^ 2 * starRingEnd ℂ (z i) := hsimp
    _ = -ζ ^ 2 * (-starRingEnd ℂ (ζ ^ 3) * z i) := by rw [hci]
    _ = (starRingEnd ℂ ζ * ζ) ^ 2 * (starRingEnd ℂ ζ * z i) := by rw [map_pow]; ring
    _ = starRingEnd ℂ ζ * z i := by rw [hζconj, one_pow, one_mul]

private lemma psiZ_s_eq_one {y : C3} (hyy : dotC y y ≠ 0) (hs : ‖dotC y y‖ = normSqC y) :
    psiZ y = fun i => -(dotC y y / (‖dotC y y‖ : ℂ)) * y i := by
  have hyy_pos : 0 < ‖dotC y y‖ := norm_pos_iff.mpr hyy
  have hnsq_pos : 0 < normSqC y := by rw [← hs]; exact hyy_pos
  set ζ : ℂ := -(dotC y y / (‖dotC y y‖ : ℂ))
  have hζ_norm : ‖ζ‖ = 1 := by
    simp only [ζ, norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg hyy_pos.le,
      div_self hyy_pos.ne']
  have hζnsq : Complex.normSq ζ = 1 := by rw [Complex.normSq_eq_norm_sq, hζ_norm, one_pow]
  have hζconj : starRingEnd ℂ ζ * ζ = 1 := by
    rw [mul_comm, Complex.mul_conj, hζnsq, Complex.ofReal_one]
  obtain ⟨η, hηsq, hηnorm⟩ := exists_unit_sqrt ζ hζ_norm
  have hdot' : dotC y y = -((normSqC y : ℝ) : ℂ) * η ^ 2 := by
    rw [hηsq, ← hs]
    dsimp [ζ]
    field_simp [show (‖dotC y y‖ : ℂ) ≠ 0 by exact_mod_cast hyy_pos.ne']
  obtain ⟨hconj, hcr⟩ := s_eq_one_conj hηnorm hdot'
  have hs1 : ‖dotC y y‖ / normSqC y = 1 := by rw [hs, div_self hnsq_pos.ne']
  ext i
  simp only [psiZ, hyy, ↓reduceIte, hs1, hcr, ofRealV, Pi.zero_apply, Complex.ofReal_zero,
    mul_zero, add_zero, sub_self, one_pow, zero_mul, zero_div, Real.sqrt_zero, zero_sub, zero_add]
  have hci : starRingEnd ℂ (y i) = -starRingEnd ℂ ζ * y i := by
    simpa [hηsq] using hconj i
  have hsimp : (-1 : ℂ) * ((ζ * y i + ζ ^ 2 * starRingEnd ℂ (y i)) / 2) +
      Complex.I * ((ζ * y i - ζ ^ 2 * starRingEnd ℂ (y i)) / (2 * Complex.I)) =
      -ζ ^ 2 * starRingEnd ℂ (y i) := by
    field_simp [Complex.I_ne_zero]
    ring
  rw [show -(dotC y y / (‖dotC y y‖ : ℂ)) = ζ from rfl]
  calc _
      = (-1 : ℂ) * ((ζ * y i + ζ ^ 2 * starRingEnd ℂ (y i)) / 2) +
        Complex.I * ((ζ * y i - ζ ^ 2 * starRingEnd ℂ (y i)) / (2 * Complex.I)) := by
          push_cast; ring
    _ = -ζ ^ 2 * starRingEnd ℂ (y i) := hsimp
    _ = -ζ ^ 2 * (-starRingEnd ℂ ζ * y i) := by rw [hci]
    _ = (starRingEnd ℂ ζ * ζ) * (ζ * y i) := by ring
    _ = ζ * y i := by rw [hζconj, one_mul]

private lemma psiVec_mem_and_phi_psi (y : C3) :
    psiVec y ∈ varietySet ∧ phiCore (psiZ y) (psiW y) = y := by
  by_cases hyy : dotC y y = 0
  · have hZ : psiZ y = y := by simp [psiZ, hyy]
    have hW : psiW y = 0 := by simp [psiW, hyy]
    refine ⟨?_, ?_⟩
    · simp only [varietySet, Set.mem_ofPred_eq, brieskornPoly, map_add, map_pow, MvPolynomial.eval_X,
        psiVec, hZ, hW]
      have : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + 0 ^ 3 = dotC y y := by simp [dotC]; ring
      rw [this, hyy]
    · rw [hZ, hW]; simp [phiCore]
  · have hyy_pos : 0 < ‖dotC y y‖ := norm_pos_iff.mpr hyy
    have hnsq_le : ‖dotC y y‖ ≤ normSqC y := norm_dotC_le_normSqC y
    have hnsq_pos : 0 < normSqC y := lt_of_lt_of_le hyy_pos hnsq_le
    set r : ℝ := radC y
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hnsq_pos
    have hr_sq : r ^ 2 = normSqC y := radC_sq y
    set s : ℝ := ‖dotC y y‖ / normSqC y
    have hs0 : 0 < s := div_pos hyy_pos hnsq_pos
    have hs1 : s ≤ 1 := (div_le_one hnsq_pos).mpr hnsq_le
    by_cases hs_eq1 : s = 1
    · have hnorm_eq : ‖dotC y y‖ = normSqC y := by
        have := congrArg (· * normSqC y) hs_eq1
        rwa [div_mul_cancel₀ _ hnsq_pos.ne', one_mul] at this
      have hZ := psiZ_s_eq_one hyy hnorm_eq
      set ζ : ℂ := -(dotC y y / (‖dotC y y‖ : ℂ))
      have hζ_norm : ‖ζ‖ = 1 := by
        simp only [ζ, norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg hyy_pos.le,
          div_self hyy_pos.ne']
      have hζnsq : Complex.normSq ζ = 1 := by rw [Complex.normSq_eq_norm_sq, hζ_norm, one_pow]
      have hζconj : starRingEnd ℂ ζ * ζ = 1 := by
        rw [mul_comm, Complex.mul_conj, hζnsq, Complex.ofReal_one]
      have hW_eq : psiW y = (cbrtR ‖dotC y y‖ : ℂ) * ζ := by
        simp only [psiW, hyy, ↓reduceIte, ζ]; ring
      have hW_norm : ‖psiW y‖ = cbrtR ‖dotC y y‖ := by
        rw [hW_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (cbrtR_nonneg hyy_pos.le),
          hζ_norm, mul_one]
      have hW_ne : psiW y ≠ 0 := by
        rw [← norm_pos_iff, hW_norm]; exact Real.rpow_pos_of_pos hyy_pos _
      have hW_cube : psiW y ^ 3 = -(ζ ^ 2 * dotC y y) := by
        rw [hW_eq, mul_pow, ← Complex.ofReal_pow, cbrtR_cube hyy_pos.le]
        dsimp [ζ]
        field_simp [show (‖dotC y y‖ : ℂ) ≠ 0 by exact_mod_cast hyy_pos.ne']
      have hdotZ : dotC (psiZ y) (psiZ y) = ζ ^ 2 * dotC y y := by
        rw [hZ]; simp only [dotC]; ring
      have hmem : psiVec y ∈ varietySet := by
        simp only [varietySet, Set.mem_ofPred_eq, brieskornPoly, map_add, map_pow,
          MvPolynomial.eval_X, psiVec]
        have : psiZ y 0 ^ 2 + psiZ y 1 ^ 2 + psiZ y 2 ^ 2 = dotC (psiZ y) (psiZ y) := by
          simp [dotC]; ring
        rw [this, hdotZ, hW_cube, add_neg_cancel]
      have hZ_normSq : normSqC (psiZ y) = normSqC y := by
        rw [hZ]; exact normSqC_smul_unit y ζ hζnsq
      have hW_norm_cube : ‖psiW y‖ ^ 3 = normSqC (psiZ y) := by
        rw [hW_norm, cbrtR_cube hyy_pos.le, hnorm_eq, hZ_normSq]
      have hW_div : psiW y / (‖psiW y‖ : ℂ) = ζ := by
        rw [hW_norm, hW_eq]
        have hne : (cbrtR ‖dotC y y‖ : ℂ) ≠ 0 := by
          exact_mod_cast (Real.rpow_pos_of_pos hyy_pos ((1 : ℝ) / 3)).ne'
        field_simp [hne]
      refine ⟨hmem, ?_⟩
      rw [phiCore_s_eq_one hW_ne (by rw [hdotZ, hW_cube, add_neg_cancel]) hW_norm_cube,
        hW_div, hZ]
      ext i
      rw [← mul_assoc, hζconj, one_mul]
    · have hs_lt1 : s < 1 := lt_of_le_of_ne hs1 hs_eq1
      set ζ : ℂ := -(dotC y y / (‖dotC y y‖ : ℂ))
      have hζ_norm : ‖ζ‖ = 1 := by
        simp only [ζ, norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg hyy_pos.le,
          div_self hyy_pos.ne']
      obtain ⟨η, hηsq, hηnorm⟩ := exists_unit_sqrt ζ hζ_norm
      have hdot_y : dotC y y = -((r ^ 2 * s : ℝ) : ℂ) * η ^ 2 := by
        rw [hηsq, hr_sq]
        have hs_mul : normSqC y * s = ‖dotC y y‖ := mul_div_cancel₀ _ hnsq_pos.ne'
        rw [hs_mul]
        dsimp [ζ]
        field_simp [show (‖dotC y y‖ : ℂ) ≠ 0 by exact_mod_cast hyy_pos.ne']
      obtain ⟨N, hNorth, hNdet, hy_rep⟩ :=
        build_SO3_frame hr_pos hs0 hs_lt1 hηnorm hr_sq.symm hdot_y
      obtain ⟨hZ_rep, hW_rep⟩ := psiZ_eq_frame_formula hr_pos hs0 hs_lt1 hηnorm hNorth hNdet hy_rep
      have hηre_im : η.re ^ 2 + η.im ^ 2 = 1 := by
        have := Complex.normSq_eq_norm_sq η
        rw [hηnorm, one_pow, Complex.normSq_apply] at this; nlinarith
      let H := quatMat s η.re η.im
      have hHorth : H * Hᵀ = 1 := quatMat_mul_transpose hs0.le hs_lt1.le hηre_im
      have hHorth' : Hᵀ * H = 1 := quatMat_transpose_mul hs0.le hs_lt1.le hηre_im
      have hHdet : H.det = 1 := quatMat_det hs0.le hs_lt1.le hηre_im
      let M := N * Hᵀ
      have hMorth : Mᵀ * M = 1 := by
        dsimp [M]
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
          ← Matrix.mul_assoc Nᵀ N Hᵀ, hNorth, Matrix.one_mul, hHorth]
      have hMdet : M.det = 1 := by
        dsimp [M]
        rw [Matrix.det_mul, Matrix.det_transpose, hNdet, hHdet, mul_one]
      have hmem : psiVec y ∈ varietySet := by
        simp only [varietySet, Set.mem_ofPred_eq, brieskornPoly, map_add, map_pow,
          MvPolynomial.eval_X, psiVec]
        have h1 : psiZ y 0 ^ 2 + psiZ y 1 ^ 2 + psiZ y 2 ^ 2 = dotC (psiZ y) (psiZ y) := by
          simp [dotC]; ring
        rw [h1, hZ_rep, hW_rep]
        have hdotZ : dotC (fun i => (r : ℂ) * η ^ 3 * matMulVec M (stdVec s) i)
            (fun i => (r : ℂ) * η ^ 3 * matMulVec M (stdVec s) i) =
            ((r : ℂ) * η ^ 3) ^ 2 * dotC (matMulVec M (stdVec s)) (matMulVec M (stdVec s)) := by
          simp only [dotC]; ring
        have hcbrt3 : ((r ^ 2 * s) ^ ((1 : ℝ) / 3)) ^ 3 = r ^ 2 * s :=
          cbrtR_cube (by positivity)
        rw [hdotZ, dotC_matMulVec_orth hMorth, dotC_stdVec hs0.le hs_lt1.le]
        simp only [mul_pow, ← Complex.ofReal_pow, hcbrt3]
        push_cast; ring
      have hinv : phiCore (psiZ y) (psiW y) = y := by
        rw [phiCore_eq_frame_formula hr_pos hs0 hs_lt1 hηnorm hW_rep hMorth hMdet hZ_rep]
        have hMH : M * H = N := by
          dsimp [M]; rw [Matrix.mul_assoc, hHorth', Matrix.mul_one]
        rw [hMH, ← hy_rep]
      exact ⟨hmem, hinv⟩

private noncomputable def psiMap (y : C3) : Variety :=
  ⟨psiVec y, (psiVec_mem_and_phi_psi y).1⟩

private lemma phiMap_psiMap (y : C3) : phiMap (psiMap y) = y := by
  have hproj : proj3 (psiMap y).1 = psiZ y := by ext i; fin_cases i <;> rfl
  change phiCore (proj3 (psiMap y).1) (psiW y) = y
  rw [hproj]
  exact (psiVec_mem_and_phi_psi y).2

private lemma psiMap_phiMap (p : Variety) : psiMap (phiMap p) = p := by
  let z := proj3 p.1
  let w := p.1 3
  have hdot : dotC z z + w ^ 3 = 0 := variety_eq_dotC p
  by_cases hw : w = 0
  · have hphi : phiMap p = z := by simp [phiMap, phiCore, z, w, hw]
    have hdot0 : dotC z z = 0 := by simpa [hw] using hdot
    apply Subtype.ext
    ext i
    fin_cases i
    · change psiZ (phiMap p) 0 = p.1 0; rw [hphi]; simp [psiZ, hdot0, z, proj3]
    · change psiZ (phiMap p) 1 = p.1 1; rw [hphi]; simp [psiZ, hdot0, z, proj3]
    · change psiZ (phiMap p) 2 = p.1 2; rw [hphi]; simp [psiZ, hdot0, z, proj3]
    · change psiW (phiMap p) = p.1 3; rw [hphi]; simp [psiW, hdot0]; exact hw.symm
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hnorm_w : ‖w‖ ^ 3 = ‖dotC z z‖ := norm_w_cube_eq_norm_dotC p
    have hnsq_le : ‖w‖ ^ 3 ≤ normSqC z := hnorm_w ▸ norm_dotC_le_normSqC z
    have hnsq_pos : 0 < normSqC z := lt_of_lt_of_le (by positivity) hnsq_le
    set r : ℝ := radC z
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hnsq_pos
    have hr_sq : r ^ 2 = normSqC z := radC_sq z
    set s : ℝ := ‖w‖ ^ 3 / normSqC z
    have hs0 : 0 < s := div_pos (by positivity) hnsq_pos
    have hs1 : s ≤ 1 := (div_le_one hnsq_pos).mpr hnsq_le
    by_cases hs_eq1 : s = 1
    · have hs_eq : ‖w‖ ^ 3 = normSqC z := by
        have := congrArg (· * normSqC z) hs_eq1
        rwa [div_mul_cancel₀ _ hnsq_pos.ne', one_mul] at this
      have hphi : phiMap p = fun i => starRingEnd ℂ (w / (‖w‖ : ℂ)) * z i :=
        phiCore_s_eq_one hw hdot hs_eq
      set ζ : ℂ := w / (‖w‖ : ℂ)
      have hζ_norm : ‖ζ‖ = 1 := by
        simp only [ζ, norm_div, Complex.norm_real, Real.norm_of_nonneg hw_pos.le,
          div_self hw_pos.ne']
      have hζnsq : Complex.normSq ζ = 1 := by rw [Complex.normSq_eq_norm_sq, hζ_norm, one_pow]
      have hζconj : starRingEnd ℂ ζ * ζ = 1 := by
        rw [mul_comm, Complex.mul_conj, hζnsq, Complex.ofReal_one]
      have hphi_normSq : normSqC (phiMap p) = normSqC z := by
        rw [hphi]
        exact normSqC_smul_unit z (starRingEnd ℂ ζ) (by simp [hζnsq])
      have hphi_dot : dotC (phiMap p) (phiMap p) = -((‖w‖ ^ 3 : ℝ) : ℂ) * ζ := by
        rw [hphi]
        have h1 : dotC (fun i => starRingEnd ℂ ζ * z i) (fun i => starRingEnd ℂ ζ * z i) =
            (starRingEnd ℂ ζ) ^ 2 * dotC z z := by simp only [dotC]; ring
        have h2 : dotC z z = -w ^ 3 := eq_neg_of_add_eq_zero_left hdot
        have hw_eq : w = (‖w‖ : ℂ) * ζ := by
          dsimp [ζ]; field_simp [show (‖w‖ : ℂ) ≠ 0 by exact_mod_cast hw_pos.ne']
        rw [h1, h2]
        calc starRingEnd ℂ ζ ^ 2 * -w ^ 3
            = starRingEnd ℂ ζ ^ 2 * -(((‖w‖ : ℂ) * ζ) ^ 3) := by rw [← hw_eq]
          _ = -((‖w‖ ^ 3 : ℝ) : ℂ) * ζ * (starRingEnd ℂ ζ * ζ) ^ 2 := by push_cast; ring
          _ = -((‖w‖ ^ 3 : ℝ) : ℂ) * ζ := by rw [hζconj, one_pow, mul_one]
      have hphi_dot_norm : ‖dotC (phiMap p) (phiMap p)‖ = ‖w‖ ^ 3 := by
        rw [hphi_dot, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          hζ_norm, mul_one]
      have hphi_dot_ne : dotC (phiMap p) (phiMap p) ≠ 0 := by
        rw [← norm_pos_iff, hphi_dot_norm]; positivity
      have hphi_div : -(dotC (phiMap p) (phiMap p) / (‖dotC (phiMap p) (phiMap p)‖ : ℂ)) = ζ := by
        rw [hphi_dot_norm, hphi_dot]
        have hne : ((‖w‖ ^ 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : ‖w‖ ^ 3 ≠ 0)
        field_simp [hne]
      have hZ : psiZ (phiMap p) = z := by
        rw [psiZ_s_eq_one hphi_dot_ne (by rw [hphi_dot_norm, hphi_normSq, hs_eq]), hphi_div, hphi]
        ext i
        rw [← mul_assoc, mul_comm ζ, hζconj, one_mul]
      have hW : psiW (phiMap p) = w := by
        simp only [psiW, hphi_dot_ne, ↓reduceIte]
        calc -(cbrtR ‖dotC (phiMap p) (phiMap p)‖ : ℂ) *
              (dotC (phiMap p) (phiMap p) / (‖dotC (phiMap p) (phiMap p)‖ : ℂ))
            = (cbrtR (‖w‖ ^ 3) : ℂ) *
              (-(dotC (phiMap p) (phiMap p) / (‖dotC (phiMap p) (phiMap p)‖ : ℂ))) := by
              rw [hphi_dot_norm]; ring
          _ = (‖w‖ : ℂ) * ζ := by
              rw [hphi_div]
              have hcbrt : cbrtR (‖w‖ ^ 3) = ‖w‖ := by
                rw [cbrtR, ← Real.rpow_natCast, ← Real.rpow_mul hw_pos.le]
                norm_num
              rw [hcbrt]
          _ = w := by
              dsimp [ζ]; field_simp [show (‖w‖ : ℂ) ≠ 0 by exact_mod_cast hw_pos.ne']
      apply Subtype.ext
      ext i
      fin_cases i
      · exact congrFun hZ 0
      · exact congrFun hZ 1
      · exact congrFun hZ 2
      · exact hW
    · have hs_lt1 : s < 1 := lt_of_le_of_ne hs1 hs_eq1
      set ζ : ℂ := w / (‖w‖ : ℂ)
      have hζ_norm : ‖ζ‖ = 1 := by
        simp only [ζ, norm_div, Complex.norm_real, Real.norm_of_nonneg hw_pos.le,
          div_self hw_pos.ne']
      obtain ⟨η, hηsq, hηnorm⟩ := exists_unit_sqrt ζ hζ_norm
      have hw_rep : w = ((r ^ 2 * s) ^ ((1 : ℝ) / 3) : ℝ) * η ^ 2 := by
        have hr2s : r ^ 2 * s = ‖w‖ ^ 3 := by
          rw [hr_sq]; exact mul_div_cancel₀ _ hnsq_pos.ne'
        have hcbrt : (r ^ 2 * s) ^ ((1 : ℝ) / 3) = ‖w‖ := by
          rw [hr2s, ← Real.rpow_natCast, ← Real.rpow_mul hw_pos.le]
          norm_num
        rw [hcbrt, hηsq]
        dsimp [ζ]
        field_simp [show (‖w‖ : ℂ) ≠ 0 by exact_mod_cast hw_pos.ne']
      have hdot_z : dotC z z = -((r ^ 2 * s : ℝ) : ℂ) * (η ^ 3) ^ 2 := by
        have h1 : dotC z z = -w ^ 3 := eq_neg_of_add_eq_zero_left hdot
        have hcbrt3 : ((r ^ 2 * s) ^ ((1 : ℝ) / 3)) ^ 3 = r ^ 2 * s :=
          cbrtR_cube (by positivity)
        rw [h1, hw_rep, mul_pow, ← Complex.ofReal_pow, hcbrt3]
        ring
      have hη3_norm : ‖η ^ 3‖ = 1 := by rw [norm_pow, hηnorm, one_pow]
      obtain ⟨M, hMorth, hMdet, hz_rep⟩ :=
        build_SO3_frame hr_pos hs0 hs_lt1 hη3_norm hr_sq.symm hdot_z
      have hphi_rep : phiMap p =
          fun i => (r : ℂ) * η * matMulVec (M * quatMat s η.re η.im) (stdVec s) i :=
        phiCore_eq_frame_formula hr_pos hs0 hs_lt1 hηnorm hw_rep hMorth hMdet hz_rep
      have hηre_im : η.re ^ 2 + η.im ^ 2 = 1 := by
        have := Complex.normSq_eq_norm_sq η
        rw [hηnorm, one_pow, Complex.normSq_apply] at this; nlinarith
      let H := quatMat s η.re η.im
      have hHorth : H * Hᵀ = 1 := quatMat_mul_transpose hs0.le hs_lt1.le hηre_im
      have hHorth' : Hᵀ * H = 1 := quatMat_transpose_mul hs0.le hs_lt1.le hηre_im
      have hHdet : H.det = 1 := quatMat_det hs0.le hs_lt1.le hηre_im
      let N := M * H
      have hNorth : Nᵀ * N = 1 := by
        dsimp [N]
        rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ M H, hMorth,
          Matrix.one_mul, hHorth']
      have hNdet : N.det = 1 := by
        dsimp [N]; rw [Matrix.det_mul, hMdet, hHdet, mul_one]
      obtain ⟨hZ_rep, hW_rep⟩ :=
        psiZ_eq_frame_formula hr_pos hs0 hs_lt1 hηnorm hNorth hNdet hphi_rep
      have hZ : psiZ (phiMap p) = z := by
        rw [hZ_rep]
        have hNHT : N * Hᵀ = M := by dsimp [N]; rw [Matrix.mul_assoc, hHorth, Matrix.mul_one]
        rw [hNHT, ← hz_rep]
      have hW : psiW (phiMap p) = w := hW_rep.trans hw_rep.symm
      apply Subtype.ext
      ext i
      fin_cases i
      · exact congrFun hZ 0
      · exact congrFun hZ 1
      · exact congrFun hZ 2
      · exact hW

/-! ### Continuity of `phiMap` and `psiMap` -/

private lemma normSqC_phiMap (p : Variety) : normSqC (phiMap p) = normSqC (proj3 p.1) := by
  let z := proj3 p.1
  let w := p.1 3
  have hdot : dotC z z + w ^ 3 = 0 := variety_eq_dotC p
  by_cases hw : w = 0
  · simp [phiMap, phiCore, w, hw]
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hnorm_w : ‖w‖ ^ 3 = ‖dotC z z‖ := norm_w_cube_eq_norm_dotC p
    have hnsq_le : ‖w‖ ^ 3 ≤ normSqC z := hnorm_w ▸ norm_dotC_le_normSqC z
    have hnsq_pos : 0 < normSqC z := lt_of_lt_of_le (by positivity) hnsq_le
    set r : ℝ := radC z
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hnsq_pos
    have hr_sq : r ^ 2 = normSqC z := radC_sq z
    set s : ℝ := ‖w‖ ^ 3 / normSqC z
    have hs0 : 0 < s := div_pos (by positivity) hnsq_pos
    have hs1 : s ≤ 1 := (div_le_one hnsq_pos).mpr hnsq_le
    by_cases hs_eq1 : s = 1
    · have hs_eq : ‖w‖ ^ 3 = normSqC z := by
        have := congrArg (· * normSqC z) hs_eq1
        rwa [div_mul_cancel₀ _ hnsq_pos.ne', one_mul] at this
      rw [phiMap, phiCore_s_eq_one hw hdot hs_eq]
      have hζ_norm : ‖w / (‖w‖ : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hw_pos.le, div_self hw_pos.ne']
      exact normSqC_smul_unit z _
        (by rw [Complex.normSq_eq_norm_sq, Complex.norm_conj, hζ_norm, one_pow])
    · have hs_lt1 : s < 1 := lt_of_le_of_ne hs1 hs_eq1
      set ζ : ℂ := w / (‖w‖ : ℂ)
      have hζ_norm : ‖ζ‖ = 1 := by
        simp only [ζ, norm_div, Complex.norm_real, Real.norm_of_nonneg hw_pos.le,
          div_self hw_pos.ne']
      obtain ⟨η, hηsq, hηnorm⟩ := exists_unit_sqrt ζ hζ_norm
      have hw_rep : w = ((r ^ 2 * s) ^ ((1 : ℝ) / 3) : ℝ) * η ^ 2 := by
        have hr2s : r ^ 2 * s = ‖w‖ ^ 3 := by
          rw [hr_sq]; exact mul_div_cancel₀ _ hnsq_pos.ne'
        have hcbrt : (r ^ 2 * s) ^ ((1 : ℝ) / 3) = ‖w‖ := by
          rw [hr2s, ← Real.rpow_natCast, ← Real.rpow_mul hw_pos.le]
          norm_num
        rw [hcbrt, hηsq]
        dsimp [ζ]
        field_simp [show (‖w‖ : ℂ) ≠ 0 by exact_mod_cast hw_pos.ne']
      have hdot_z : dotC z z = -((r ^ 2 * s : ℝ) : ℂ) * (η ^ 3) ^ 2 := by
        have h1 : dotC z z = -w ^ 3 := eq_neg_of_add_eq_zero_left hdot
        have hcbrt3 : ((r ^ 2 * s) ^ ((1 : ℝ) / 3)) ^ 3 = r ^ 2 * s :=
          cbrtR_cube (by positivity)
        rw [h1, hw_rep, mul_pow, ← Complex.ofReal_pow, hcbrt3]
        ring
      have hη3_norm : ‖η ^ 3‖ = 1 := by rw [norm_pow, hηnorm, one_pow]
      obtain ⟨M, hMorth, hMdet, hz_rep⟩ :=
        build_SO3_frame hr_pos hs0 hs_lt1 hη3_norm hr_sq.symm hdot_z
      rw [phiMap, phiCore_eq_frame_formula hr_pos hs0 hs_lt1 hηnorm hw_rep hMorth hMdet hz_rep]
      have hηnsq : Complex.normSq η = 1 := by rw [Complex.normSq_eq_norm_sq, hηnorm, one_pow]
      have hηre_im : η.re ^ 2 + η.im ^ 2 = 1 := by
        have := hηnsq; rw [Complex.normSq_apply] at this; nlinarith
      let N := M * quatMat s η.re η.im
      have hNorth : Nᵀ * N = 1 := by
        dsimp [N]
        rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ M _, hMorth,
          Matrix.one_mul, quatMat_transpose_mul hs0.le hs_lt1.le hηre_im]
      have h2 : normSqC (fun i => (r : ℂ) * η * matMulVec N (stdVec s) i) =
          r ^ 2 * normSqC (matMulVec N (stdVec s)) := by
        simp only [normSqC, map_mul, Complex.normSq_ofReal, hηnsq, mul_one]; ring
      rw [h2, normSqC_matMulVec_orth hNorth, normSqC_stdVec hs0.le hs_lt1.le, mul_one, hr_sq]

private lemma normSqC_psiZ (y : C3) : normSqC (psiZ y) = normSqC y := by
  have h := normSqC_phiMap (psiMap y)
  rw [phiMap_psiMap] at h
  have hproj : proj3 (psiMap y).1 = psiZ y := by
    ext i; fin_cases i <;> rfl
  rw [hproj] at h
  exact h.symm

private lemma continuous_normSqC : Continuous normSqC := by
  unfold normSqC
  fun_prop

private lemma continuous_radC : Continuous radC :=
  Real.continuous_sqrt.comp continuous_normSqC

private lemma continuous_dotC : Continuous (fun z : C3 => dotC z z) := by
  unfold dotC
  fun_prop

private lemma continuous_crossR_C3 :
    Continuous (fun z : C3 => ofRealV (crossR (reV z) (imV z))) := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;>
    (dsimp [ofRealV, crossR, reV, imV]
     fun_prop)

private lemma coord_norm_le_radC (z : C3) (i : Fin 3) : ‖z i‖ ≤ radC z := by
  have h1 : Complex.normSq (z i) ≤ normSqC z := by
    fin_cases i <;> dsimp [normSqC] <;>
      linarith [Complex.normSq_nonneg (z 0), Complex.normSq_nonneg (z 1),
        Complex.normSq_nonneg (z 2)]
  have h2 : ‖z i‖ ^ 2 ≤ radC z ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, radC_sq]; exact h1
  have hrad_nn : 0 ≤ radC z := Real.sqrt_nonneg _
  nlinarith [norm_nonneg (z i)]

private lemma crossR_coord_le_normSqC (z : C3) (i : Fin 3) :
    ‖(crossR (reV z) (imV z) i : ℂ)‖ ≤ normSqC z := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  have h1 : (crossR (reV z) (imV z) i) ^ 2 ≤ normSqR (crossR (reV z) (imV z)) := by
    fin_cases i <;> dsimp [normSqR, dotR] <;>
      nlinarith [sq_nonneg (crossR (reV z) (imV z) 0), sq_nonneg (crossR (reV z) (imV z) 1),
        sq_nonneg (crossR (reV z) (imV z) 2)]
  have hcr_nn : 0 ≤ normSqR (crossR (reV z) (imV z)) := by
    dsimp [normSqR, dotR]
    nlinarith [sq_nonneg (crossR (reV z) (imV z) 0), sq_nonneg (crossR (reV z) (imV z) 1),
      sq_nonneg (crossR (reV z) (imV z) 2)]
  have h2 : 4 * normSqR (crossR (reV z) (imV z)) ≤ normSqC z ^ 2 := by
    linarith [normSq_dotC_add_four_cross z, Complex.normSq_nonneg (dotC z z)]
  have h3 : |crossR (reV z) (imV z) i| ^ 2 ≤ normSqC z ^ 2 := by
    rw [sq_abs]; linarith
  nlinarith [abs_nonneg (crossR (reV z) (imV z) i), normSqC_nonneg z]

private lemma phiCore_sub_bound {z : C3} {w : ℂ} (hnsq : 0 < normSqC z)
    (hs1 : ‖w‖ ^ 3 / normSqC z ≤ 1) (i : Fin 3) :
    let s := ‖w‖ ^ 3 / normSqC z
    ‖phiCore z w i - z i‖ ≤
      (2 * s + (1 - Real.sqrt (1 - s ^ 2)) +
        |1 - Real.sqrt ((1 - s) / (1 + s)) * (1 - s)| + 2 * s +
        8 * Real.sqrt s) * radC z := by
  intro s
  have hs0 : 0 ≤ s := div_nonneg (by positivity) hnsq.le
  have hr_pos : 0 < radC z := Real.sqrt_pos.mpr hnsq
  by_cases hw : w = 0
  · simp only [phiCore, hw, ↓reduceIte, sub_self, norm_zero]
    have hs_zero : s = 0 := by simp [s, hw]
    rw [hs_zero]
    have hnonneg : 0 ≤ (2 * 0 + (1 - Real.sqrt (1 - 0 ^ 2)) +
        |1 - Real.sqrt ((1 - 0) / (1 + 0)) * (1 - 0)| + 2 * 0 + 8 * Real.sqrt 0) * radC z := by
      norm_num
    exact hnonneg
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    set ζ : ℂ := w / (‖w‖ : ℂ)
    have hζ_norm : ‖ζ‖ = 1 := by
      simp only [ζ, norm_div, Complex.norm_real, Real.norm_of_nonneg hw_pos.le,
        div_self hw_pos.ne']
    have hζnsq : Complex.normSq ζ = 1 := by rw [Complex.normSq_eq_norm_sq, hζ_norm, one_pow]
    have hζconj : starRingEnd ℂ ζ * ζ = 1 := by
      rw [mul_comm, Complex.mul_conj, hζnsq, Complex.ofReal_one]
    have hc_le : |ζ.re| ≤ 1 := by
      have := Complex.abs_re_le_norm ζ; rwa [hζ_norm] at this
    have hsn_le : |ζ.im| ≤ 1 := by
      have := Complex.abs_im_le_norm ζ; rwa [hζ_norm] at this
    let uRot := (starRingEnd ℂ ζ * z i + ζ ^ 2 * starRingEnd ℂ (z i)) / 2
    let vRot := (starRingEnd ℂ ζ * z i - ζ ^ 2 * starRingEnd ℂ (z i)) / (2 * Complex.I)
    have hz_split : z i = ζ * uRot + (Complex.I * ζ) * vRot := by
      dsimp [uRot, vRot]
      have : ζ * ((starRingEnd ℂ ζ * z i + ζ ^ 2 * starRingEnd ℂ (z i)) / 2) +
          Complex.I * ζ * ((starRingEnd ℂ ζ * z i - ζ ^ 2 * starRingEnd ℂ (z i)) / (2 * Complex.I)) =
          (starRingEnd ℂ ζ * ζ) * z i := by
        field_simp [Complex.I_ne_zero]; ring
      rw [this, hζconj, one_mul]
    have huRot_norm : ‖uRot‖ ≤ radC z := by
      dsimp [uRot]
      rw [norm_div, Complex.norm_ofNat]
      have htri := norm_add_le (starRingEnd ℂ ζ * z i) (ζ ^ 2 * starRingEnd ℂ (z i))
      simp only [norm_mul, Complex.norm_conj, norm_pow, hζ_norm, one_pow, one_mul] at htri
      linarith [coord_norm_le_radC z i]
    have hvRot_norm : ‖vRot‖ ≤ radC z := by
      dsimp [vRot]
      rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
      have htri := norm_sub_le (starRingEnd ℂ ζ * z i) (ζ ^ 2 * starRingEnd ℂ (z i))
      simp only [norm_mul, Complex.norm_conj, norm_pow, hζ_norm, one_pow, one_mul] at htri
      linarith [coord_norm_le_radC z i]
    let coefU : ℂ := (((1 - s) * ζ.re - s : ℝ) : ℂ) +
      Complex.I * ((Real.sqrt (1 - s ^ 2) * ζ.im : ℝ) : ℂ)
    let coefV : ℂ := ((-Real.sqrt ((1 - s) / (1 + s)) * (1 - s) * ζ.im : ℝ) : ℂ) +
      Complex.I * (((1 - s) * ζ.re + s : ℝ) : ℂ)
    let coefE3 : ℂ :=
      (-(2 * Real.sqrt s / (radC z * Real.sqrt (1 + s)) : ℝ) : ℂ) *
        ((ζ + 1) * (Real.sqrt ((1 - s) / 2) : ℂ) +
          (ζ - 1) * (Real.sqrt ((1 + s) / 2) : ℂ))
    have hdiff_eq : phiCore z w i - z i =
        (coefU - ζ) * uRot + (coefV - Complex.I * ζ) * vRot +
        coefE3 * (crossR (reV z) (imV z) i : ℂ) := by
      have hphi_val : phiCore z w i =
          coefU * uRot + coefV * vRot + coefE3 * (crossR (reV z) (imV z) i : ℂ) := by
        simp only [phiCore, hw, ↓reduceIte, ofRealV]
        rfl
      rw [hphi_val]
      calc coefU * uRot + coefV * vRot + coefE3 * (crossR (reV z) (imV z) i : ℂ) - z i
          = coefU * uRot + coefV * vRot + coefE3 * (crossR (reV z) (imV z) i : ℂ) -
              (ζ * uRot + (Complex.I * ζ) * vRot) := by rw [← hz_split]
        _ = (coefU - ζ) * uRot + (coefV - Complex.I * ζ) * vRot +
              coefE3 * (crossR (reV z) (imV z) i : ℂ) := by ring
    have hU_sub : ‖coefU - ζ‖ ≤ 2 * s + (1 - Real.sqrt (1 - s ^ 2)) := by
      have hζ_eq : ζ = (ζ.re : ℂ) + Complex.I * (ζ.im : ℂ) :=
        (Complex.re_add_im ζ).symm.trans (by ring)
      have h1 : coefU - ζ =
          ((-s * (ζ.re + 1) : ℝ) : ℂ) +
            Complex.I * (((Real.sqrt (1 - s ^ 2) - 1) * ζ.im : ℝ) : ℂ) := by
        calc coefU - ζ
            = (((1 - s) * ζ.re - s : ℝ) : ℂ) +
                Complex.I * ((Real.sqrt (1 - s ^ 2) * ζ.im : ℝ) : ℂ) -
                ((ζ.re : ℂ) + Complex.I * (ζ.im : ℂ)) := by rw [← hζ_eq]
          _ = ((-s * (ζ.re + 1) : ℝ) : ℂ) +
                Complex.I * (((Real.sqrt (1 - s ^ 2) - 1) * ζ.im : ℝ) : ℂ) := by push_cast; ring
      rw [h1]
      have htri := norm_add_le (((-s * (ζ.re + 1) : ℝ) : ℂ))
        (Complex.I * (((Real.sqrt (1 - s ^ 2) - 1) * ζ.im : ℝ) : ℂ))
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs] at htri
      have hb1 : |-s * (ζ.re + 1)| ≤ 2 * s := by
        rw [abs_mul, abs_neg, abs_of_nonneg hs0]
        have : |ζ.re + 1| ≤ 2 := by
          calc |ζ.re + 1| ≤ |ζ.re| + |(1 : ℝ)| := abs_add_le _ _
            _ ≤ 1 + 1 := by rw [abs_one]; linarith
            _ = 2 := by norm_num
        nlinarith
      have hb2 : |(Real.sqrt (1 - s ^ 2) - 1) * ζ.im| ≤ 1 - Real.sqrt (1 - s ^ 2) := by
        rw [abs_mul]
        have hsq_le : Real.sqrt (1 - s ^ 2) ≤ 1 := by
          rw [Real.sqrt_le_one]; nlinarith
        rw [abs_of_nonpos (by linarith)]
        have : 0 ≤ 1 - Real.sqrt (1 - s ^ 2) := by linarith
        nlinarith [abs_nonneg ζ.im]
      linarith
    have hV_sub : ‖coefV - Complex.I * ζ‖ ≤
        |1 - Real.sqrt ((1 - s) / (1 + s)) * (1 - s)| + 2 * s := by
      have hIζ : Complex.I * ζ = (-(ζ.im : ℂ)) + Complex.I * (ζ.re : ℂ) := by
        have hζ_eq : ζ = (ζ.re : ℂ) + Complex.I * (ζ.im : ℂ) :=
          (Complex.re_add_im ζ).symm.trans (by ring)
        calc Complex.I * ζ = Complex.I * ((ζ.re : ℂ) + Complex.I * (ζ.im : ℂ)) := by rw [← hζ_eq]
          _ = (-(ζ.im : ℂ)) + Complex.I * (ζ.re : ℂ) := by ring_nf; rw [Complex.I_sq]; ring
      have h1 : coefV - Complex.I * ζ =
          (((1 - Real.sqrt ((1 - s) / (1 + s)) * (1 - s)) * ζ.im : ℝ) : ℂ) +
            Complex.I * ((s * (1 - ζ.re) : ℝ) : ℂ) := by
        dsimp [coefV]; rw [hIζ]; push_cast; ring
      rw [h1]
      have htri := norm_add_le (((1 - Real.sqrt ((1 - s) / (1 + s)) * (1 - s)) * ζ.im : ℝ) : ℂ)
        (Complex.I * ((s * (1 - ζ.re) : ℝ) : ℂ))
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs] at htri
      have hb1 : |(1 - Real.sqrt ((1 - s) / (1 + s)) * (1 - s)) * ζ.im| ≤
          |1 - Real.sqrt ((1 - s) / (1 + s)) * (1 - s)| := by
        rw [abs_mul]
        nlinarith [abs_nonneg (1 - Real.sqrt ((1 - s) / (1 + s)) * (1 - s)), abs_nonneg ζ.im]
      have hb2 : |s * (1 - ζ.re)| ≤ 2 * s := by
        rw [abs_mul, abs_of_nonneg hs0]
        have : |1 - ζ.re| ≤ 2 := by
          calc |1 - ζ.re| ≤ |(1 : ℝ)| + |ζ.re| := abs_sub _ _
            _ ≤ 1 + 1 := by rw [abs_one]; linarith
            _ = 2 := by norm_num
        nlinarith
      linarith
    have hE3_bound : ‖coefE3 * (crossR (reV z) (imV z) i : ℂ)‖ ≤ 8 * Real.sqrt s * radC z := by
      rw [norm_mul]
      have hcoef : ‖coefE3‖ ≤ 8 * Real.sqrt s / radC z := by
        dsimp [coefE3]
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hsq1ps : 1 ≤ Real.sqrt (1 + s) := by
          rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
        have hfrac : 2 * Real.sqrt s / (radC z * Real.sqrt (1 + s)) ≤ 2 * Real.sqrt s / radC z := by
          apply div_le_div_of_nonneg_left (by positivity) hr_pos
          nlinarith
        have hsum_le : ‖(ζ + 1) * (Real.sqrt ((1 - s) / 2) : ℂ) +
            (ζ - 1) * (Real.sqrt ((1 + s) / 2) : ℂ)‖ ≤ 4 := by
          have htri := norm_add_le ((ζ + 1) * (Real.sqrt ((1 - s) / 2) : ℂ))
            ((ζ - 1) * (Real.sqrt ((1 + s) / 2) : ℂ))
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.norm_of_nonneg (Real.sqrt_nonneg _)] at htri
          have hp_le : Real.sqrt ((1 - s) / 2) ≤ 1 := by
            rw [Real.sqrt_le_one]; linarith
          have hq_le : Real.sqrt ((1 + s) / 2) ≤ 1 := by
            rw [Real.sqrt_le_one]; linarith
          have h1 : ‖ζ + 1‖ ≤ 2 := by
            calc ‖ζ + 1‖ ≤ ‖ζ‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
              _ = 2 := by rw [hζ_norm, norm_one]; norm_num
          have h2 : ‖ζ - 1‖ ≤ 2 := by
            calc ‖ζ - 1‖ ≤ ‖ζ‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
              _ = 2 := by rw [hζ_norm, norm_one]; norm_num
          nlinarith [norm_nonneg (ζ + 1), norm_nonneg (ζ - 1),
            Real.sqrt_nonneg ((1 - s) / 2), Real.sqrt_nonneg ((1 + s) / 2)]
        have hmul := mul_le_mul hfrac hsum_le (norm_nonneg _) (by positivity)
        exact hmul.trans_eq (by ring)
      have hcr : ‖(crossR (reV z) (imV z) i : ℂ)‖ ≤ radC z ^ 2 := by
        rw [radC_sq]; exact crossR_coord_le_normSqC z i
      calc ‖coefE3‖ * ‖(crossR (reV z) (imV z) i : ℂ)‖
          ≤ (8 * Real.sqrt s / radC z) * radC z ^ 2 :=
            mul_le_mul hcoef hcr (norm_nonneg _) (by positivity)
        _ = 8 * Real.sqrt s * radC z := by field_simp [hr_pos.ne']
    rw [hdiff_eq]
    have htri1 := norm_add_le ((coefU - ζ) * uRot + (coefV - Complex.I * ζ) * vRot)
      (coefE3 * (crossR (reV z) (imV z) i : ℂ))
    have htri2 := norm_add_le ((coefU - ζ) * uRot) ((coefV - Complex.I * ζ) * vRot)
    rw [norm_mul, norm_mul] at htri2
    have hterm1 : ‖coefU - ζ‖ * ‖uRot‖ ≤ (2 * s + (1 - Real.sqrt (1 - s ^ 2))) * radC z :=
      mul_le_mul hU_sub huRot_norm (norm_nonneg _) (by
        have : Real.sqrt (1 - s ^ 2) ≤ 1 := by rw [Real.sqrt_le_one]; nlinarith
        linarith)
    have hterm2 : ‖coefV - Complex.I * ζ‖ * ‖vRot‖ ≤
        (|1 - Real.sqrt ((1 - s) / (1 + s)) * (1 - s)| + 2 * s) * radC z :=
      mul_le_mul hV_sub hvRot_norm (norm_nonneg _) (by
        linarith [abs_nonneg (1 - Real.sqrt ((1 - s) / (1 + s)) * (1 - s))])
    linarith

private lemma psiZ_sub_bound {y : C3} (hnsq : 0 < normSqC y) (i : Fin 3) :
    let s := ‖dotC y y‖ / normSqC y
    ‖psiZ y i - y i‖ ≤
      (2 * s + (1 - Real.sqrt (1 - s ^ 2)) +
        |1 - Real.sqrt ((1 - s) / (1 + s)) * (1 - s)| + 2 * s +
        8 * Real.sqrt s) * radC y := by
  intro s
  have hs0 : 0 ≤ s := div_nonneg (norm_nonneg _) hnsq.le
  have hs1 : s ≤ 1 := (div_le_one hnsq).mpr (norm_dotC_le_normSqC y)
  have hr_pos : 0 < radC y := Real.sqrt_pos.mpr hnsq
  by_cases hyy : dotC y y = 0
  · simp only [psiZ, hyy, ↓reduceIte, sub_self, norm_zero]
    have hs_zero : s = 0 := by simp [s, hyy]
    rw [hs_zero]
    have hnonneg : 0 ≤ (2 * 0 + (1 - Real.sqrt (1 - 0 ^ 2)) +
        |1 - Real.sqrt ((1 - 0) / (1 + 0)) * (1 - 0)| + 2 * 0 + 8 * Real.sqrt 0) * radC y := by
      norm_num
    exact hnonneg
  · have hyy_pos : 0 < ‖dotC y y‖ := norm_pos_iff.mpr hyy
    set ζ : ℂ := -(dotC y y / (‖dotC y y‖ : ℂ))
    have hζ_norm : ‖ζ‖ = 1 := by
      simp only [ζ, norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg hyy_pos.le,
        div_self hyy_pos.ne']
    have hζnsq : Complex.normSq ζ = 1 := by rw [Complex.normSq_eq_norm_sq, hζ_norm, one_pow]
    have hζconj : starRingEnd ℂ ζ * ζ = 1 := by
      rw [mul_comm, Complex.mul_conj, hζnsq, Complex.ofReal_one]
    have hc_le : |ζ.re| ≤ 1 := by
      have := Complex.abs_re_le_norm ζ; rwa [hζ_norm] at this
    have hsn_le : |ζ.im| ≤ 1 := by
      have := Complex.abs_im_le_norm ζ; rwa [hζ_norm] at this
    let aRot := (ζ * y i + ζ ^ 2 * starRingEnd ℂ (y i)) / 2
    let bRot := (ζ * y i - ζ ^ 2 * starRingEnd ℂ (y i)) / (2 * Complex.I)
    have hy_split : y i = starRingEnd ℂ ζ * aRot + (Complex.I * starRingEnd ℂ ζ) * bRot := by
      dsimp [aRot, bRot]
      have : starRingEnd ℂ ζ * ((ζ * y i + ζ ^ 2 * starRingEnd ℂ (y i)) / 2) +
          Complex.I * starRingEnd ℂ ζ * ((ζ * y i - ζ ^ 2 * starRingEnd ℂ (y i)) / (2 * Complex.I)) =
          (starRingEnd ℂ ζ * ζ) * y i := by
        field_simp [Complex.I_ne_zero]; ring
      rw [this, hζconj, one_mul]
    have haRot_norm : ‖aRot‖ ≤ radC y := by
      dsimp [aRot]
      rw [norm_div, Complex.norm_ofNat]
      have htri := norm_add_le (ζ * y i) (ζ ^ 2 * starRingEnd ℂ (y i))
      simp only [norm_mul, Complex.norm_conj, norm_pow, hζ_norm, one_pow, one_mul] at htri
      linarith [coord_norm_le_radC y i]
    have hbRot_norm : ‖bRot‖ ≤ radC y := by
      dsimp [bRot]
      rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
      have htri := norm_sub_le (ζ * y i) (ζ ^ 2 * starRingEnd ℂ (y i))
      simp only [norm_mul, Complex.norm_conj, norm_pow, hζ_norm, one_pow, one_mul] at htri
      linarith [coord_norm_le_radC y i]
    let coefA : ℂ := (((1 - s) * ζ.re - s : ℝ) : ℂ) -
      Complex.I * ((Real.sqrt (1 - s ^ 2) * ζ.im : ℝ) : ℂ)
    let coefB : ℂ := ((Real.sqrt ((1 - s) / (1 + s)) * (1 - s) * ζ.im : ℝ) : ℂ) +
      Complex.I * (((1 - s) * ζ.re + s : ℝ) : ℂ)
    let coefE3 : ℂ :=
      ((2 * Real.sqrt s / (radC y * Real.sqrt (1 + s)) : ℝ) : ℂ) *
        ((ζ ^ 2 + ζ) * (Real.sqrt ((1 - s) / 2) : ℂ) -
          (ζ ^ 2 - ζ) * (Real.sqrt ((1 + s) / 2) : ℂ))
    have hdiff_eq : psiZ y i - y i =
        (coefA - starRingEnd ℂ ζ) * aRot + (coefB - Complex.I * starRingEnd ℂ ζ) * bRot +
        coefE3 * (crossR (reV y) (imV y) i : ℂ) := by
      have hpsi_val : psiZ y i =
          coefA * aRot + coefB * bRot + coefE3 * (crossR (reV y) (imV y) i : ℂ) := by
        simp only [psiZ, hyy, ↓reduceIte, ofRealV]
        rfl
      rw [hpsi_val]
      calc coefA * aRot + coefB * bRot + coefE3 * (crossR (reV y) (imV y) i : ℂ) - y i
          = coefA * aRot + coefB * bRot + coefE3 * (crossR (reV y) (imV y) i : ℂ) -
              (starRingEnd ℂ ζ * aRot + (Complex.I * starRingEnd ℂ ζ) * bRot) := by rw [← hy_split]
        _ = (coefA - starRingEnd ℂ ζ) * aRot + (coefB - Complex.I * starRingEnd ℂ ζ) * bRot +
              coefE3 * (crossR (reV y) (imV y) i : ℂ) := by ring
    have hconjζ_eq : starRingEnd ℂ ζ = (ζ.re : ℂ) - Complex.I * (ζ.im : ℂ) := by
      apply Complex.ext <;> simp
    have hA_sub : ‖coefA - starRingEnd ℂ ζ‖ ≤ 2 * s + (1 - Real.sqrt (1 - s ^ 2)) := by
      have h1 : coefA - starRingEnd ℂ ζ =
          ((-s * (ζ.re + 1) : ℝ) : ℂ) +
            Complex.I * (((1 - Real.sqrt (1 - s ^ 2)) * ζ.im : ℝ) : ℂ) := by
        dsimp [coefA]; rw [hconjζ_eq]; push_cast; ring
      rw [h1]
      have htri := norm_add_le (((-s * (ζ.re + 1) : ℝ) : ℂ))
        (Complex.I * (((1 - Real.sqrt (1 - s ^ 2)) * ζ.im : ℝ) : ℂ))
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs] at htri
      have hb1 : |-s * (ζ.re + 1)| ≤ 2 * s := by
        rw [abs_mul, abs_neg, abs_of_nonneg hs0]
        have : |ζ.re + 1| ≤ 2 := by
          calc |ζ.re + 1| ≤ |ζ.re| + |(1 : ℝ)| := abs_add_le _ _
            _ ≤ 1 + 1 := by rw [abs_one]; linarith
            _ = 2 := by norm_num
        nlinarith
      have hb2 : |(1 - Real.sqrt (1 - s ^ 2)) * ζ.im| ≤ 1 - Real.sqrt (1 - s ^ 2) := by
        rw [abs_mul]
        have hsq_le : Real.sqrt (1 - s ^ 2) ≤ 1 := by rw [Real.sqrt_le_one]; nlinarith
        rw [abs_of_nonneg (by linarith)]
        nlinarith [abs_nonneg ζ.im]
      linarith
    have hB_sub : ‖coefB - Complex.I * starRingEnd ℂ ζ‖ ≤
        |1 - Real.sqrt ((1 - s) / (1 + s)) * (1 - s)| + 2 * s := by
      have hIconj : Complex.I * starRingEnd ℂ ζ = (ζ.im : ℂ) + Complex.I * (ζ.re : ℂ) := by
        rw [hconjζ_eq]; ring_nf; rw [Complex.I_sq]; ring
      have h1 : coefB - Complex.I * starRingEnd ℂ ζ =
          ((-(1 - Real.sqrt ((1 - s) / (1 + s)) * (1 - s)) * ζ.im : ℝ) : ℂ) +
            Complex.I * ((s * (1 - ζ.re) : ℝ) : ℂ) := by
        dsimp [coefB]; rw [hIconj]; push_cast; ring
      rw [h1]
      have htri := norm_add_le ((-(1 - Real.sqrt ((1 - s) / (1 + s)) * (1 - s)) * ζ.im : ℝ) : ℂ)
        (Complex.I * ((s * (1 - ζ.re) : ℝ) : ℂ))
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs] at htri
      have hb1 : |-(1 - Real.sqrt ((1 - s) / (1 + s)) * (1 - s)) * ζ.im| ≤
          |1 - Real.sqrt ((1 - s) / (1 + s)) * (1 - s)| := by
        rw [abs_mul, abs_neg]
        nlinarith [abs_nonneg (1 - Real.sqrt ((1 - s) / (1 + s)) * (1 - s)), abs_nonneg ζ.im]
      have hb2 : |s * (1 - ζ.re)| ≤ 2 * s := by
        rw [abs_mul, abs_of_nonneg hs0]
        have : |1 - ζ.re| ≤ 2 := by
          calc |1 - ζ.re| ≤ |(1 : ℝ)| + |ζ.re| := abs_sub _ _
            _ ≤ 1 + 1 := by rw [abs_one]; linarith
            _ = 2 := by norm_num
        nlinarith
      linarith
    have hE3_bound : ‖coefE3 * (crossR (reV y) (imV y) i : ℂ)‖ ≤ 8 * Real.sqrt s * radC y := by
      rw [norm_mul]
      have hcoef : ‖coefE3‖ ≤ 8 * Real.sqrt s / radC y := by
        dsimp [coefE3]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hsq1ps : 1 ≤ Real.sqrt (1 + s) := by
          rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
        have hfrac : 2 * Real.sqrt s / (radC y * Real.sqrt (1 + s)) ≤ 2 * Real.sqrt s / radC y := by
          apply div_le_div_of_nonneg_left (by positivity) hr_pos
          nlinarith
        have hsum_le : ‖(ζ ^ 2 + ζ) * (Real.sqrt ((1 - s) / 2) : ℂ) -
            (ζ ^ 2 - ζ) * (Real.sqrt ((1 + s) / 2) : ℂ)‖ ≤ 4 := by
          have htri := norm_sub_le ((ζ ^ 2 + ζ) * (Real.sqrt ((1 - s) / 2) : ℂ))
            ((ζ ^ 2 - ζ) * (Real.sqrt ((1 + s) / 2) : ℂ))
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.norm_of_nonneg (Real.sqrt_nonneg _)] at htri
          have hp_le : Real.sqrt ((1 - s) / 2) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
          have hq_le : Real.sqrt ((1 + s) / 2) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
          have h1 : ‖ζ ^ 2 + ζ‖ ≤ 2 := by
            calc ‖ζ ^ 2 + ζ‖ ≤ ‖ζ ^ 2‖ + ‖ζ‖ := norm_add_le _ _
              _ = 2 := by rw [norm_pow, hζ_norm, one_pow]; norm_num
          have h2 : ‖ζ ^ 2 - ζ‖ ≤ 2 := by
            calc ‖ζ ^ 2 - ζ‖ ≤ ‖ζ ^ 2‖ + ‖ζ‖ := norm_sub_le _ _
              _ = 2 := by rw [norm_pow, hζ_norm, one_pow]; norm_num
          nlinarith [norm_nonneg (ζ ^ 2 + ζ), norm_nonneg (ζ ^ 2 - ζ),
            Real.sqrt_nonneg ((1 - s) / 2), Real.sqrt_nonneg ((1 + s) / 2)]
        have hmul := mul_le_mul hfrac hsum_le (norm_nonneg _) (by positivity)
        exact hmul.trans_eq (by ring)
      have hcr : ‖(crossR (reV y) (imV y) i : ℂ)‖ ≤ radC y ^ 2 := by
        rw [radC_sq]; exact crossR_coord_le_normSqC y i
      calc ‖coefE3‖ * ‖(crossR (reV y) (imV y) i : ℂ)‖
          ≤ (8 * Real.sqrt s / radC y) * radC y ^ 2 :=
            mul_le_mul hcoef hcr (norm_nonneg _) (by positivity)
        _ = 8 * Real.sqrt s * radC y := by field_simp [hr_pos.ne']
    rw [hdiff_eq]
    have htri1 := norm_add_le ((coefA - starRingEnd ℂ ζ) * aRot +
      (coefB - Complex.I * starRingEnd ℂ ζ) * bRot)
      (coefE3 * (crossR (reV y) (imV y) i : ℂ))
    have htri2 := norm_add_le ((coefA - starRingEnd ℂ ζ) * aRot)
      ((coefB - Complex.I * starRingEnd ℂ ζ) * bRot)
    rw [norm_mul, norm_mul] at htri2
    have hterm1 : ‖coefA - starRingEnd ℂ ζ‖ * ‖aRot‖ ≤
        (2 * s + (1 - Real.sqrt (1 - s ^ 2))) * radC y :=
      mul_le_mul hA_sub haRot_norm (norm_nonneg _) (by
        have : Real.sqrt (1 - s ^ 2) ≤ 1 := by rw [Real.sqrt_le_one]; nlinarith
        linarith)
    have hterm2 : ‖coefB - Complex.I * starRingEnd ℂ ζ‖ * ‖bRot‖ ≤
        (|1 - Real.sqrt ((1 - s) / (1 + s)) * (1 - s)| + 2 * s) * radC y :=
      mul_le_mul hB_sub hbRot_norm (norm_nonneg _) (by
        linarith [abs_nonneg (1 - Real.sqrt ((1 - s) / (1 + s)) * (1 - s))])
    linarith

private noncomputable def errFun (s : ℝ) : ℝ :=
  2 * s + (1 - Real.sqrt (1 - s ^ 2)) +
    |1 - Real.sqrt ((1 - s) / (1 + s)) * (1 - s)| + 2 * s + 8 * Real.sqrt s

private lemma tendsto_errFun_zero : Filter.Tendsto errFun (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hc : ContinuousAt errFun 0 := by
    unfold errFun
    have h1 : ContinuousAt (fun s : ℝ => (1 - s) / (1 + s)) 0 :=
      (continuousAt_const.sub continuousAt_id).div
        (continuousAt_const.add continuousAt_id) (by norm_num)
    fun_prop (disch := norm_num)
  have h0 : errFun 0 = 0 := by simp [errFun]
  rw [ContinuousAt, h0] at hc
  exact hc

private lemma continuous_phiMap : Continuous phiMap := by
  rw [continuous_iff_continuousAt]
  intro p₀
  by_cases h0 : p₀ = origin
  · subst h0
    rw [continuousAt_pi]
    intro i
    have hphi0 : phiMap origin i = 0 := by
      simp [phiMap, phiCore, origin, proj3]
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hrad_cont : ContinuousAt (fun p : Variety => radC (proj3 p.1)) origin :=
      continuous_radC.continuousAt.comp
        ((continuous_pi fun j => (continuous_apply j.castSucc).comp continuous_subtype_val).continuousAt)
    have hrad0 : radC (proj3 origin.1) = 0 := by simp [radC, normSqC, proj3, origin]
    have hmem : {p : Variety | radC (proj3 p.1) < ε} ∈ 𝓝 origin := by
      have := hrad_cont.tendsto.eventually (gt_mem_nhds (by rwa [hrad0]))
      exact this
    rw [Metric.mem_nhds_iff] at hmem
    rcases hmem with ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, fun p hp => ?_⟩
    rw [hphi0, dist_zero_right]
    have h1 : ‖phiMap p i‖ ≤ radC (phiMap p) := coord_norm_le_radC (phiMap p) i
    have h2 : radC (phiMap p) = radC (proj3 p.1) := by
      simp only [radC, normSqC_phiMap]
    have h3 : radC (proj3 p.1) < ε := hball hp
    linarith
  · have hnsq0 : 0 < normSqC (proj3 p₀.1) := by
      have hz0 : proj3 p₀.1 ≠ 0 := mt (proj3_eq_zero_iff p₀).mp h0
      exact lt_of_le_of_ne (normSqC_nonneg _) (Ne.symm (mt (normSqC_eq_zero_iff _).mp hz0))
    by_cases hw0 : p₀.1 3 = 0
    · rw [continuousAt_pi]
      intro i
      have hphi0 : phiMap p₀ i = proj3 p₀.1 i := by simp [phiMap, phiCore, hw0]
      have hproj_cont : Continuous (fun p : Variety => proj3 p.1) :=
        continuous_pi fun j => (continuous_apply j.castSucc).comp continuous_subtype_val
      have hw_cont : Continuous (fun p : Variety => p.1 3) :=
        (continuous_apply (3 : Fin 4)).comp continuous_subtype_val
      have hs_cont : ContinuousAt (fun p : Variety => ‖p.1 3‖ ^ 3 / normSqC (proj3 p.1)) p₀ :=
        ((hw_cont.norm.pow 3).continuousAt).div
          (continuous_normSqC.comp hproj_cont).continuousAt hnsq0.ne'
      have hs0_val : ‖p₀.1 3‖ ^ 3 / normSqC (proj3 p₀.1) = 0 := by simp [hw0]
      have herr_tend : Filter.Tendsto
          (fun p : Variety => errFun (‖p.1 3‖ ^ 3 / normSqC (proj3 p.1)) * radC (proj3 p.1))
          (𝓝 p₀) (𝓝 0) := by
        have h1 : Filter.Tendsto (fun p : Variety => errFun (‖p.1 3‖ ^ 3 / normSqC (proj3 p.1)))
            (𝓝 p₀) (𝓝 0) :=
          tendsto_errFun_zero.comp (by simpa [hs0_val] using hs_cont.tendsto)
        have h2 : Filter.Tendsto (fun p : Variety => radC (proj3 p.1))
            (𝓝 p₀) (𝓝 (radC (proj3 p₀.1))) :=
          (continuous_radC.comp hproj_cont).continuousAt.tendsto
        simpa [zero_mul] using h1.mul h2
      have hdiff_tend : Filter.Tendsto (fun p : Variety => phiMap p i - proj3 p.1 i) (𝓝 p₀) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero_norm' ?_ herr_tend
        have hpos_ev : ∀ᶠ p in 𝓝 p₀, 0 < normSqC (proj3 p.1) :=
          (continuous_normSqC.comp hproj_cont).continuousAt.tendsto.eventually (lt_mem_nhds hnsq0)
        filter_upwards [hpos_ev] with p hp
        have hs1 : ‖p.1 3‖ ^ 3 / normSqC (proj3 p.1) ≤ 1 := by
          rw [div_le_one hp, norm_w_cube_eq_norm_dotC]
          exact norm_dotC_le_normSqC (proj3 p.1)
        simpa [Real.norm_eq_abs, abs_norm, phiMap, errFun] using phiCore_sub_bound hp hs1 i
      have hsum := hdiff_tend.add (((continuous_apply i).comp hproj_cont).continuousAt.tendsto)
      rw [ContinuousAt, hphi0]
      simpa [zero_add] using hsum
    · have hproj_cont : Continuous (fun p : Variety => proj3 p.1) :=
        continuous_pi fun j => (continuous_apply j.castSucc).comp continuous_subtype_val
      have hw_cont : Continuous (fun p : Variety => p.1 3) :=
        (continuous_apply (3 : Fin 4)).comp continuous_subtype_val
      have hw_open : ∀ᶠ p in 𝓝 p₀, p.1 3 ≠ 0 :=
        hw_cont.continuousAt.tendsto.eventually (isOpen_ne.mem_nhds hw0)
      let rawPhi : Variety → C3 := fun p =>
        let z := proj3 p.1
        let w := p.1 3
        let r : ℝ := radC z
        let s : ℝ := ‖w‖ ^ 3 / normSqC z
        let ζ : ℂ := w / (‖w‖ : ℂ)
        let c : ℝ := ζ.re
        let sn : ℝ := ζ.im
        let uRot : C3 := fun i => (starRingEnd ℂ ζ * z i + ζ ^ 2 * starRingEnd ℂ (z i)) / 2
        let vRot : C3 := fun i => (starRingEnd ℂ ζ * z i - ζ ^ 2 * starRingEnd ℂ (z i)) / (2 * Complex.I)
        let coefU : ℂ := (((1 - s) * c - s : ℝ) : ℂ) +
          Complex.I * ((Real.sqrt (1 - s ^ 2) * sn : ℝ) : ℂ)
        let coefV : ℂ := ((-Real.sqrt ((1 - s) / (1 + s)) * (1 - s) * sn : ℝ) : ℂ) +
          Complex.I * (((1 - s) * c + s : ℝ) : ℂ)
        let coefE3 : ℂ :=
          (-(2 * Real.sqrt s / (r * Real.sqrt (1 + s)) : ℝ) : ℂ) *
            ((ζ + 1) * (Real.sqrt ((1 - s) / 2) : ℂ) +
              (ζ - 1) * (Real.sqrt ((1 + s) / 2) : ℂ))
        let cr : C3 := ofRealV (crossR (reV z) (imV z))
        fun i => coefU * uRot i + coefV * vRot i + coefE3 * cr i
      have hev_eq : phiMap =ᶠ[𝓝 p₀] rawPhi := by
        filter_upwards [hw_open] with p hp
        simp [phiMap, phiCore, rawPhi, hp]
      refine ContinuousAt.congr ?_ hev_eq.symm
      rw [continuousAt_pi]
      intro i
      have hnormw0 : (‖p₀.1 3‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw0
      have hrad0 : radC (proj3 p₀.1) ≠ 0 := (Real.sqrt_pos.mpr hnsq0).ne'
      have h1ps0 : 1 + ‖p₀.1 3‖ ^ 3 / normSqC (proj3 p₀.1) ≠ 0 := by
        have : 0 ≤ ‖p₀.1 3‖ ^ 3 / normSqC (proj3 p₀.1) := div_nonneg (by positivity) hnsq0.le
        linarith
      have hsq1ps0 : Real.sqrt (1 + ‖p₀.1 3‖ ^ 3 / normSqC (proj3 p₀.1)) ≠ 0 := by
        have : 0 < 1 + ‖p₀.1 3‖ ^ 3 / normSqC (proj3 p₀.1) := by
          have : 0 ≤ ‖p₀.1 3‖ ^ 3 / normSqC (proj3 p₀.1) := div_nonneg (by positivity) hnsq0.le
          linarith
        exact (Real.sqrt_pos.mpr this).ne'
      have hs_cont : ContinuousAt (fun p : Variety => ‖p.1 3‖ ^ 3 / normSqC (proj3 p.1)) p₀ :=
        ((hw_cont.norm.pow 3).continuousAt).div
          (continuous_normSqC.comp hproj_cont).continuousAt hnsq0.ne'
      have hζ_cont : ContinuousAt (fun p : Variety => p.1 3 / (‖p.1 3‖ : ℂ)) p₀ :=
        hw_cont.continuousAt.div (Complex.continuous_ofReal.comp hw_cont.norm).continuousAt hnormw0
      have hzi_cont : ContinuousAt (fun p : Variety => proj3 p.1 i) p₀ :=
        ((continuous_apply i).comp hproj_cont).continuousAt
      have hcr_cont : ContinuousAt (fun p : Variety => ofRealV (crossR (reV (proj3 p.1)) (imV (proj3 p.1))) i) p₀ :=
        ((continuous_apply i).comp (continuous_crossR_C3.comp hproj_cont)).continuousAt
      have hr_cont : ContinuousAt (fun p : Variety => radC (proj3 p.1)) p₀ :=
        (continuous_radC.comp hproj_cont).continuousAt
      have hu_cont : ContinuousAt (fun p : Variety =>
          (starRingEnd ℂ (p.1 3 / (‖p.1 3‖ : ℂ)) * proj3 p.1 i +
            (p.1 3 / (‖p.1 3‖ : ℂ)) ^ 2 * starRingEnd ℂ (proj3 p.1 i)) / 2) p₀ :=
        (((Complex.continuous_conj.continuousAt.comp hζ_cont).mul hzi_cont).add
          ((hζ_cont.pow 2).mul (Complex.continuous_conj.continuousAt.comp hzi_cont))).div_const 2
      have hv_cont : ContinuousAt (fun p : Variety =>
          (starRingEnd ℂ (p.1 3 / (‖p.1 3‖ : ℂ)) * proj3 p.1 i -
            (p.1 3 / (‖p.1 3‖ : ℂ)) ^ 2 * starRingEnd ℂ (proj3 p.1 i)) / (2 * Complex.I)) p₀ :=
        (((Complex.continuous_conj.continuousAt.comp hζ_cont).mul hzi_cont).sub
          ((hζ_cont.pow 2).mul (Complex.continuous_conj.continuousAt.comp hzi_cont))).div_const _
      have hcU_cont : ContinuousAt (fun p : Variety =>
          let s := ‖p.1 3‖ ^ 3 / normSqC (proj3 p.1)
          let ζ := p.1 3 / (‖p.1 3‖ : ℂ)
          (((1 - s) * ζ.re - s : ℝ) : ℂ) +
            Complex.I * ((Real.sqrt (1 - s ^ 2) * ζ.im : ℝ) : ℂ)) p₀ := by
        have hre : ContinuousAt (fun p : Variety => (p.1 3 / (‖p.1 3‖ : ℂ)).re) p₀ :=
          Complex.continuous_re.continuousAt.comp hζ_cont
        have him : ContinuousAt (fun p : Variety => (p.1 3 / (‖p.1 3‖ : ℂ)).im) p₀ :=
          Complex.continuous_im.continuousAt.comp hζ_cont
        have h1 : ContinuousAt (fun p : Variety =>
            (1 - ‖p.1 3‖ ^ 3 / normSqC (proj3 p.1)) * (p.1 3 / (‖p.1 3‖ : ℂ)).re -
              ‖p.1 3‖ ^ 3 / normSqC (proj3 p.1)) p₀ :=
          ((continuousAt_const.sub hs_cont).mul hre).sub hs_cont
        have h2 : ContinuousAt (fun p : Variety =>
            Real.sqrt (1 - (‖p.1 3‖ ^ 3 / normSqC (proj3 p.1)) ^ 2) *
              (p.1 3 / (‖p.1 3‖ : ℂ)).im) p₀ :=
          (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (hs_cont.pow 2))).mul him
        exact (Complex.continuous_ofReal.continuousAt.comp h1).add
          (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp h2))
      have hcV_cont : ContinuousAt (fun p : Variety =>
          let s := ‖p.1 3‖ ^ 3 / normSqC (proj3 p.1)
          let ζ := p.1 3 / (‖p.1 3‖ : ℂ)
          ((-Real.sqrt ((1 - s) / (1 + s)) * (1 - s) * ζ.im : ℝ) : ℂ) +
            Complex.I * (((1 - s) * ζ.re + s : ℝ) : ℂ)) p₀ := by
        have hre : ContinuousAt (fun p : Variety => (p.1 3 / (‖p.1 3‖ : ℂ)).re) p₀ :=
          Complex.continuous_re.continuousAt.comp hζ_cont
        have him : ContinuousAt (fun p : Variety => (p.1 3 / (‖p.1 3‖ : ℂ)).im) p₀ :=
          Complex.continuous_im.continuousAt.comp hζ_cont
        have hdiv : ContinuousAt (fun p : Variety =>
            (1 - ‖p.1 3‖ ^ 3 / normSqC (proj3 p.1)) / (1 + ‖p.1 3‖ ^ 3 / normSqC (proj3 p.1))) p₀ :=
          (continuousAt_const.sub hs_cont).div (continuousAt_const.add hs_cont) h1ps0
        have h1 : ContinuousAt (fun p : Variety =>
            -Real.sqrt ((1 - ‖p.1 3‖ ^ 3 / normSqC (proj3 p.1)) /
              (1 + ‖p.1 3‖ ^ 3 / normSqC (proj3 p.1))) *
              (1 - ‖p.1 3‖ ^ 3 / normSqC (proj3 p.1)) * (p.1 3 / (‖p.1 3‖ : ℂ)).im) p₀ :=
          (((Real.continuous_sqrt.continuousAt.comp hdiv).neg).mul
            (continuousAt_const.sub hs_cont)).mul him
        have h2 : ContinuousAt (fun p : Variety =>
            (1 - ‖p.1 3‖ ^ 3 / normSqC (proj3 p.1)) * (p.1 3 / (‖p.1 3‖ : ℂ)).re +
              ‖p.1 3‖ ^ 3 / normSqC (proj3 p.1)) p₀ :=
          ((continuousAt_const.sub hs_cont).mul hre).add hs_cont
        exact (Complex.continuous_ofReal.continuousAt.comp h1).add
          (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp h2))
      have hcE3_cont : ContinuousAt (fun p : Variety =>
          let s := ‖p.1 3‖ ^ 3 / normSqC (proj3 p.1)
          let ζ := p.1 3 / (‖p.1 3‖ : ℂ)
          (-(2 * Real.sqrt s / (radC (proj3 p.1) * Real.sqrt (1 + s)) : ℝ) : ℂ) *
            ((ζ + 1) * (Real.sqrt ((1 - s) / 2) : ℂ) +
              (ζ - 1) * (Real.sqrt ((1 + s) / 2) : ℂ))) p₀ := by
        have hden : ContinuousAt (fun p : Variety =>
            radC (proj3 p.1) * Real.sqrt (1 + ‖p.1 3‖ ^ 3 / normSqC (proj3 p.1))) p₀ :=
          hr_cont.mul (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add hs_cont))
        have h1 : ContinuousAt (fun p : Variety =>
            2 * Real.sqrt (‖p.1 3‖ ^ 3 / normSqC (proj3 p.1)) /
              (radC (proj3 p.1) * Real.sqrt (1 + ‖p.1 3‖ ^ 3 / normSqC (proj3 p.1)))) p₀ :=
          (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp hs_cont)).div
            hden (mul_ne_zero hrad0 hsq1ps0)
        have hp_c : ContinuousAt (fun p : Variety =>
            (Real.sqrt ((1 - ‖p.1 3‖ ^ 3 / normSqC (proj3 p.1)) / 2) : ℂ)) p₀ :=
          Complex.continuous_ofReal.continuousAt.comp
            (Real.continuous_sqrt.continuousAt.comp ((continuousAt_const.sub hs_cont).div_const 2))
        have hq_c : ContinuousAt (fun p : Variety =>
            (Real.sqrt ((1 + ‖p.1 3‖ ^ 3 / normSqC (proj3 p.1)) / 2) : ℂ)) p₀ :=
          Complex.continuous_ofReal.continuousAt.comp
            (Real.continuous_sqrt.continuousAt.comp ((continuousAt_const.add hs_cont).div_const 2))
        have hres := ((Complex.continuous_ofReal.continuousAt.comp h1).neg).mul
          (((hζ_cont.add (continuousAt_const (y := (1 : ℂ)))).mul hp_c).add
            ((hζ_cont.sub (continuousAt_const (y := (1 : ℂ)))).mul hq_c))
        convert hres using 1
        ext p
        simp [Complex.ofReal_neg]
      exact ((hcU_cont.mul hu_cont).add (hcV_cont.mul hv_cont)).add (hcE3_cont.mul hcr_cont)

private lemma continuous_psiW : Continuous psiW := by
  rw [continuous_iff_continuousAt]
  intro y₀
  by_cases hyy0 : dotC y₀ y₀ = 0
  · have hW0 : psiW y₀ = 0 := by simp [psiW, hyy0]
    rw [ContinuousAt, hW0, tendsto_zero_iff_norm_tendsto_zero]
    have hcbrt : Continuous (fun y : C3 => cbrtR ‖dotC y y‖) :=
      (continuous_dotC.norm).rpow_const (fun _ => Or.inr (by norm_num))
    have hcbrt0 : cbrtR ‖dotC y₀ y₀‖ = 0 := by simp [hyy0, cbrtR_zero]
    refine squeeze_zero_norm' ?_ (by simpa [hcbrt0] using (hcbrt.continuousAt (x := y₀)).tendsto)
    refine Filter.Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_norm]
    by_cases hyy : dotC y y = 0
    · simp [psiW, hyy, cbrtR_zero]
    · simp only [psiW, hyy, ↓reduceIte, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (cbrtR_nonneg (norm_nonneg _)), norm_div,
        Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hyy), mul_one,
        le_refl]
  · have hev : ∀ᶠ y in 𝓝 y₀, dotC y y ≠ 0 :=
      continuous_dotC.continuousAt.tendsto.eventually (isOpen_ne.mem_nhds hyy0)
    have hcbrt : ContinuousAt (fun y : C3 => (cbrtR ‖dotC y y‖ : ℂ)) y₀ :=
      Complex.continuous_ofReal.continuousAt.comp
        ((continuous_dotC.norm).rpow_const (fun _ => Or.inr (by norm_num))).continuousAt
    have hdiv : ContinuousAt (fun y : C3 => dotC y y / (‖dotC y y‖ : ℂ)) y₀ :=
      continuous_dotC.continuousAt.div
        (Complex.continuous_ofReal.comp continuous_dotC.norm).continuousAt
        (by exact_mod_cast norm_ne_zero_iff.mpr hyy0)
    refine ContinuousAt.congr (hcbrt.neg.mul hdiv) ?_
    filter_upwards [hev] with y hy
    simp [psiW, hy]

private lemma continuous_psiZ : Continuous psiZ := by
  rw [continuous_iff_continuousAt]
  intro y₀
  by_cases h0 : y₀ = 0
  · subst h0
    rw [continuousAt_pi]
    intro i
    have hZ0 : psiZ 0 i = 0 := by simp [psiZ, dotC]
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hrad0 : radC (0 : C3) = 0 := by simp [radC, normSqC]
    have hmem : {y : C3 | radC y < ε} ∈ 𝓝 (0 : C3) :=
      continuous_radC.continuousAt.tendsto.eventually (gt_mem_nhds (by rwa [hrad0]))
    rw [Metric.mem_nhds_iff] at hmem
    rcases hmem with ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, fun y hy => ?_⟩
    rw [hZ0, dist_zero_right]
    have h1 : ‖psiZ y i‖ ≤ radC (psiZ y) := coord_norm_le_radC (psiZ y) i
    have h2 : radC (psiZ y) = radC y := by simp only [radC, normSqC_psiZ]
    have h3 : radC y < ε := hball hy
    linarith
  · have hnsq0 : 0 < normSqC y₀ :=
      lt_of_le_of_ne (normSqC_nonneg _) (Ne.symm (mt (normSqC_eq_zero_iff _).mp h0))
    by_cases hyy0 : dotC y₀ y₀ = 0
    · rw [continuousAt_pi]
      intro i
      have hZ0 : psiZ y₀ i = y₀ i := by simp [psiZ, hyy0]
      have hs_cont : ContinuousAt (fun y : C3 => ‖dotC y y‖ / normSqC y) y₀ :=
        continuous_dotC.norm.continuousAt.div continuous_normSqC.continuousAt hnsq0.ne'
      have hs0_val : ‖dotC y₀ y₀‖ / normSqC y₀ = 0 := by simp [hyy0]
      have herr_tend : Filter.Tendsto
          (fun y : C3 => errFun (‖dotC y y‖ / normSqC y) * radC y) (𝓝 y₀) (𝓝 0) := by
        have h1 := tendsto_errFun_zero.comp (by simpa [hs0_val] using hs_cont.tendsto)
        have h2 := continuous_radC.continuousAt.tendsto (x := y₀)
        simpa [zero_mul] using h1.mul h2
      have hdiff_tend : Filter.Tendsto (fun y : C3 => psiZ y i - y i) (𝓝 y₀) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero_norm' ?_ herr_tend
        have hpos_ev : ∀ᶠ y in 𝓝 y₀, 0 < normSqC y :=
          continuous_normSqC.continuousAt.tendsto.eventually (lt_mem_nhds hnsq0)
        filter_upwards [hpos_ev] with y hy
        simpa [Real.norm_eq_abs, abs_norm, errFun] using psiZ_sub_bound hy i
      have hsum := hdiff_tend.add ((continuous_apply i).continuousAt.tendsto)
      rw [ContinuousAt, hZ0]
      simpa [zero_add] using hsum
    · have hyy_open : ∀ᶠ y in 𝓝 y₀, dotC y y ≠ 0 :=
        continuous_dotC.continuousAt.tendsto.eventually (isOpen_ne.mem_nhds hyy0)
      let rawPsi : C3 → C3 := fun y =>
        let yy := dotC y y
        let r : ℝ := radC y
        let s : ℝ := ‖yy‖ / normSqC y
        let ζ : ℂ := -(yy / (‖yy‖ : ℂ))
        let c : ℝ := ζ.re
        let sn : ℝ := ζ.im
        let aRot : C3 := fun i => (ζ * y i + ζ ^ 2 * starRingEnd ℂ (y i)) / 2
        let bRot : C3 := fun i => (ζ * y i - ζ ^ 2 * starRingEnd ℂ (y i)) / (2 * Complex.I)
        let coefA : ℂ := (((1 - s) * c - s : ℝ) : ℂ) -
          Complex.I * ((Real.sqrt (1 - s ^ 2) * sn : ℝ) : ℂ)
        let coefB : ℂ := ((Real.sqrt ((1 - s) / (1 + s)) * (1 - s) * sn : ℝ) : ℂ) +
          Complex.I * (((1 - s) * c + s : ℝ) : ℂ)
        let coefE3 : ℂ :=
          ((2 * Real.sqrt s / (r * Real.sqrt (1 + s)) : ℝ) : ℂ) *
            ((ζ ^ 2 + ζ) * (Real.sqrt ((1 - s) / 2) : ℂ) -
              (ζ ^ 2 - ζ) * (Real.sqrt ((1 + s) / 2) : ℂ))
        let cr : C3 := ofRealV (crossR (reV y) (imV y))
        fun i => coefA * aRot i + coefB * bRot i + coefE3 * cr i
      have hev_eq : psiZ =ᶠ[𝓝 y₀] rawPsi := by
        filter_upwards [hyy_open] with y hy
        simp [psiZ, rawPsi, hy]
      refine ContinuousAt.congr ?_ hev_eq.symm
      rw [continuousAt_pi]
      intro i
      have hnormyy0 : (‖dotC y₀ y₀‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hyy0
      have hrad0 : radC y₀ ≠ 0 := (Real.sqrt_pos.mpr hnsq0).ne'
      have h1ps0 : 1 + ‖dotC y₀ y₀‖ / normSqC y₀ ≠ 0 := by
        have : 0 ≤ ‖dotC y₀ y₀‖ / normSqC y₀ := div_nonneg (norm_nonneg _) hnsq0.le
        linarith
      have hsq1ps0 : Real.sqrt (1 + ‖dotC y₀ y₀‖ / normSqC y₀) ≠ 0 := by
        have : 0 < 1 + ‖dotC y₀ y₀‖ / normSqC y₀ := by
          have : 0 ≤ ‖dotC y₀ y₀‖ / normSqC y₀ := div_nonneg (norm_nonneg _) hnsq0.le
          linarith
        exact (Real.sqrt_pos.mpr this).ne'
      have hs_cont : ContinuousAt (fun y : C3 => ‖dotC y y‖ / normSqC y) y₀ :=
        continuous_dotC.norm.continuousAt.div continuous_normSqC.continuousAt hnsq0.ne'
      have hζ_cont : ContinuousAt (fun y : C3 => -(dotC y y / (‖dotC y y‖ : ℂ))) y₀ :=
        (continuous_dotC.continuousAt.div
          (Complex.continuous_ofReal.comp continuous_dotC.norm).continuousAt hnormyy0).neg
      have hyi_cont : ContinuousAt (fun y : C3 => y i) y₀ := (continuous_apply i).continuousAt
      have hcr_cont : ContinuousAt (fun y : C3 => ofRealV (crossR (reV y) (imV y)) i) y₀ :=
        ((continuous_apply i).comp continuous_crossR_C3).continuousAt
      have hr_cont : ContinuousAt radC y₀ := continuous_radC.continuousAt
      have ha_cont : ContinuousAt (fun y : C3 =>
          (-(dotC y y / (‖dotC y y‖ : ℂ)) * y i +
            (-(dotC y y / (‖dotC y y‖ : ℂ))) ^ 2 * starRingEnd ℂ (y i)) / 2) y₀ :=
        ((hζ_cont.mul hyi_cont).add
          ((hζ_cont.pow 2).mul (Complex.continuous_conj.continuousAt.comp hyi_cont))).div_const 2
      have hb_cont : ContinuousAt (fun y : C3 =>
          (-(dotC y y / (‖dotC y y‖ : ℂ)) * y i -
            (-(dotC y y / (‖dotC y y‖ : ℂ))) ^ 2 * starRingEnd ℂ (y i)) / (2 * Complex.I)) y₀ :=
        ((hζ_cont.mul hyi_cont).sub
          ((hζ_cont.pow 2).mul (Complex.continuous_conj.continuousAt.comp hyi_cont))).div_const _
      have hcA_cont : ContinuousAt (fun y : C3 =>
          let s := ‖dotC y y‖ / normSqC y
          let ζ := -(dotC y y / (‖dotC y y‖ : ℂ))
          (((1 - s) * ζ.re - s : ℝ) : ℂ) -
            Complex.I * ((Real.sqrt (1 - s ^ 2) * ζ.im : ℝ) : ℂ)) y₀ := by
        have hre := Complex.continuous_re.continuousAt.comp hζ_cont
        have him := Complex.continuous_im.continuousAt.comp hζ_cont
        have h1 : ContinuousAt (fun y : C3 =>
            (1 - ‖dotC y y‖ / normSqC y) * (-(dotC y y / (‖dotC y y‖ : ℂ))).re -
              ‖dotC y y‖ / normSqC y) y₀ :=
          ((continuousAt_const.sub hs_cont).mul hre).sub hs_cont
        have h2 : ContinuousAt (fun y : C3 =>
            Real.sqrt (1 - (‖dotC y y‖ / normSqC y) ^ 2) *
              (-(dotC y y / (‖dotC y y‖ : ℂ))).im) y₀ :=
          (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (hs_cont.pow 2))).mul him
        exact (Complex.continuous_ofReal.continuousAt.comp h1).sub
          (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp h2))
      have hcB_cont : ContinuousAt (fun y : C3 =>
          let s := ‖dotC y y‖ / normSqC y
          let ζ := -(dotC y y / (‖dotC y y‖ : ℂ))
          ((Real.sqrt ((1 - s) / (1 + s)) * (1 - s) * ζ.im : ℝ) : ℂ) +
            Complex.I * (((1 - s) * ζ.re + s : ℝ) : ℂ)) y₀ := by
        have hre := Complex.continuous_re.continuousAt.comp hζ_cont
        have him := Complex.continuous_im.continuousAt.comp hζ_cont
        have hdiv : ContinuousAt (fun y : C3 =>
            (1 - ‖dotC y y‖ / normSqC y) / (1 + ‖dotC y y‖ / normSqC y)) y₀ :=
          (continuousAt_const.sub hs_cont).div (continuousAt_const.add hs_cont) h1ps0
        have h1 : ContinuousAt (fun y : C3 =>
            Real.sqrt ((1 - ‖dotC y y‖ / normSqC y) / (1 + ‖dotC y y‖ / normSqC y)) *
              (1 - ‖dotC y y‖ / normSqC y) * (-(dotC y y / (‖dotC y y‖ : ℂ))).im) y₀ :=
          ((Real.continuous_sqrt.continuousAt.comp hdiv).mul
            (continuousAt_const.sub hs_cont)).mul him
        have h2 : ContinuousAt (fun y : C3 =>
            (1 - ‖dotC y y‖ / normSqC y) * (-(dotC y y / (‖dotC y y‖ : ℂ))).re +
              ‖dotC y y‖ / normSqC y) y₀ :=
          ((continuousAt_const.sub hs_cont).mul hre).add hs_cont
        exact (Complex.continuous_ofReal.continuousAt.comp h1).add
          (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp h2))
      have hcE3_cont : ContinuousAt (fun y : C3 =>
          let s := ‖dotC y y‖ / normSqC y
          let ζ := -(dotC y y / (‖dotC y y‖ : ℂ))
          ((2 * Real.sqrt s / (radC y * Real.sqrt (1 + s)) : ℝ) : ℂ) *
            ((ζ ^ 2 + ζ) * (Real.sqrt ((1 - s) / 2) : ℂ) -
              (ζ ^ 2 - ζ) * (Real.sqrt ((1 + s) / 2) : ℂ))) y₀ := by
        have hden : ContinuousAt (fun y : C3 =>
            radC y * Real.sqrt (1 + ‖dotC y y‖ / normSqC y)) y₀ :=
          hr_cont.mul (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add hs_cont))
        have h1 : ContinuousAt (fun y : C3 =>
            2 * Real.sqrt (‖dotC y y‖ / normSqC y) /
              (radC y * Real.sqrt (1 + ‖dotC y y‖ / normSqC y))) y₀ :=
          (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp hs_cont)).div
            hden (mul_ne_zero hrad0 hsq1ps0)
        have hp_c : ContinuousAt (fun y : C3 =>
            (Real.sqrt ((1 - ‖dotC y y‖ / normSqC y) / 2) : ℂ)) y₀ :=
          Complex.continuous_ofReal.continuousAt.comp
            (Real.continuous_sqrt.continuousAt.comp ((continuousAt_const.sub hs_cont).div_const 2))
        have hq_c : ContinuousAt (fun y : C3 =>
            (Real.sqrt ((1 + ‖dotC y y‖ / normSqC y) / 2) : ℂ)) y₀ :=
          Complex.continuous_ofReal.continuousAt.comp
            (Real.continuous_sqrt.continuousAt.comp ((continuousAt_const.add hs_cont).div_const 2))
        exact (Complex.continuous_ofReal.continuousAt.comp h1).mul
          ((((hζ_cont.pow 2).add hζ_cont).mul hp_c).sub
            (((hζ_cont.pow 2).sub hζ_cont).mul hq_c))
      exact ((hcA_cont.mul ha_cont).add (hcB_cont.mul hb_cont)).add (hcE3_cont.mul hcr_cont)

private lemma continuous_psiMap : Continuous psiMap := by
  refine Continuous.subtype_mk ?_ _
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact (continuous_apply (0 : Fin 3)).comp continuous_psiZ
  · exact (continuous_apply (1 : Fin 3)).comp continuous_psiZ
  · exact (continuous_apply (2 : Fin 3)).comp continuous_psiZ
  · exact continuous_psiW

private noncomputable def varietyHomeomorph : Variety ≃ₜ (Fin 3 → ℂ) where
  toFun := phiMap
  invFun := psiMap
  left_inv := psiMap_phiMap
  right_inv := phiMap_psiMap
  continuous_toFun := continuous_phiMap
  continuous_invFun := continuous_psiMap

private lemma exists_homeomorph_C3 : ∃ e : Variety ≃ₜ (Fin 3 → ℂ), e origin = 0 := by
  refine ⟨varietyHomeomorph, ?_⟩
  ext i
  simp [varietyHomeomorph, phiMap, phiCore, origin, proj3]

end Homeomorphism

theorem main_proof :
    Irreducible brieskornPoly ∧
    IsDomain coordRing ∧
    IsIntegrallyClosed coordRing ∧
    (∀ (p : Ideal coordRing) [p.IsPrime], IsIntegrallyClosed (Localization.AtPrime p)) ∧
    (∀ p : Fin 4 → ℂ, p ∈ varietySet →
      ((∀ i : Fin 4, MvPolynomial.eval p (MvPolynomial.pderiv i brieskornPoly) = 0) ↔ p = 0)) ∧
    Module.finrank ℂ originIdeal.Cotangent = 4 ∧
    (∀ (d : ℕ) (U : Set (Fin d → ℂ)) (V : Set (Fin 4 → ℂ))
      (f : (Fin d → ℂ) → (Fin 4 → ℂ)) (g : (Fin 4 → ℂ) → (Fin d → ℂ)),
      U ∈ nhds (0 : Fin d → ℂ) → V ∈ nhds (0 : Fin 4 → ℂ) →
      f 0 = 0 → g 0 = 0 →
      DifferentiableAt ℂ f 0 → DifferentiableAt ℂ g 0 →
      (∀ u ∈ U, f u ∈ varietySet) →
      (∀ p ∈ V, p ∈ varietySet → f (g p) = p) → False) ∧
    (∃ e : Variety ≃ₜ (Fin 3 → ℂ), e origin = 0) :=
  ⟨irreducible_brieskornPoly, isDomain_coordRing, isIntegrallyClosed_coordRing,
    isIntegrallyClosed_localizations, jacobian_iff_zero, finrank_cotangent_eq_four,
    not_biholomorphic_at_origin, exists_homeomorph_C3⟩

end OMA_mo_374712_Proof

theorem OMA.solution : type_of% @OMA.S_mo_374712.main :=
  OMA_mo_374712_Proof.main_proof
