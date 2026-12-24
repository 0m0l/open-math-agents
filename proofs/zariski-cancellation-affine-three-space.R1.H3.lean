import OMAReductions.R_zariski_cancellation_affine_three_space_R1

-- Proof of zariski-cancellation-affine-three-space.R1.H3
-- Credit: @GusEllerm

open Polynomial

namespace OMA.P_zariski_cancellation_affine_three_space_R1_H3

private lemma derivation_iterate_zero {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (D : Derivation R A A) : ∀ m : ℕ, (⇑D)^[m] 0 = 0
  | 0 => rfl
  | m + 1 => by rw [Function.iterate_succ_apply, map_zero, derivation_iterate_zero D m]

private lemma derivation_iterate_add {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (D : Derivation R A A) : ∀ (m : ℕ) (x y : A), (⇑D)^[m] (x + y) = (⇑D)^[m] x + (⇑D)^[m] y
  | 0, _, _ => rfl
  | m + 1, x, y => by
    rw [Function.iterate_succ_apply, map_add, derivation_iterate_add D m,
      ← Function.iterate_succ_apply, ← Function.iterate_succ_apply]

private lemma derivation_iterate_eq_zero_of_le {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (D : Derivation R A A) {x : A} {m n : ℕ} (hm : (⇑D)^[m] x = 0) (hmn : m ≤ n) :
    (⇑D)^[n] x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Nat.add_comm, Function.iterate_add_apply, hm, derivation_iterate_zero]

private lemma derivation_iterate_leibniz {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (D : Derivation R A A) :
    ∀ (n : ℕ) (x y : A),
      (⇑D)^[n] (x * y) =
        ∑ k ∈ Finset.range (n + 1), (n.choose k) • ((⇑D)^[k] x * (⇑D)^[n - k] y)
  | 0, x, y => by simp
  | n + 1, x, y => by
    rw [Function.iterate_succ_apply', derivation_iterate_leibniz D n x y, map_sum]
    have hstep :
        ∑ k ∈ Finset.range (n + 1),
          D ((n.choose k) • ((⇑D)^[k] x * (⇑D)^[n - k] y)) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k) • ((⇑D)^[k + 1] x * (⇑D)^[n - k] y) +
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k) • ((⇑D)^[k] x * (⇑D)^[n - k + 1] y) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_nsmul, D.leibniz, smul_add]
      simp only [smul_eq_mul, Function.iterate_succ_apply']
      rw [mul_comm ((⇑D)^[n - k] y) (D ((⇑D)^[k] x)), add_comm]
    rw [hstep]
    have h1 :
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k) • ((⇑D)^[k + 1] x * (⇑D)^[n - k] y) =
        ∑ k ∈ Finset.range (n + 2),
          (if k = 0 then 0 else n.choose (k - 1)) • ((⇑D)^[k] x * (⇑D)^[n + 1 - k] y) := by
      symm
      rw [Finset.sum_range_succ']
      simp [Nat.succ_sub_succ_eq_sub]
    have h2 :
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k) • ((⇑D)^[k] x * (⇑D)^[n - k + 1] y) =
        ∑ k ∈ Finset.range (n + 2),
          (n.choose k) • ((⇑D)^[k] x * (⇑D)^[n + 1 - k] y) := by
      symm
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), zero_smul,
        add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Nat.sub_add_comm hkn]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← add_smul]
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_succ_succ]

private lemma derivation_lnd_mul {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (D : Derivation R A A) {x y : A} {m n : ℕ}
    (hm : (⇑D)^[m] x = 0) (hn : (⇑D)^[n] y = 0) :
    (⇑D)^[m + n] (x * y) = 0 := by
  rw [derivation_iterate_leibniz]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hkm : m ≤ k
  · rw [derivation_iterate_eq_zero_of_le D hm hkm, zero_mul, smul_zero]
  · have hnk : n ≤ m + n - k := by omega
    rw [derivation_iterate_eq_zero_of_le D hn hnk, mul_zero, smul_zero]

private lemma pderiv_lnd (i : Fin 4) (f : MvPolynomial (Fin 4) ℂ) :
    ∃ m : ℕ, (⇑(MvPolynomial.pderiv i : Derivation ℂ (MvPolynomial (Fin 4) ℂ)
      (MvPolynomial (Fin 4) ℂ)))^[m] f = 0 := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    exact ⟨1, by simp⟩
  | add p q hp hq =>
    obtain ⟨m, hm⟩ := hp
    obtain ⟨n, hn⟩ := hq
    refine ⟨max m n, ?_⟩
    rw [derivation_iterate_add,
      derivation_iterate_eq_zero_of_le _ hm (le_max_left m n),
      derivation_iterate_eq_zero_of_le _ hn (le_max_right m n), add_zero]
  | mul_X p j hp =>
    obtain ⟨m, hm⟩ := hp
    have hj : (⇑(MvPolynomial.pderiv i : Derivation ℂ (MvPolynomial (Fin 4) ℂ)
        (MvPolynomial (Fin 4) ℂ)))^[2] (MvPolynomial.X j) = 0 := by
      rw [Function.iterate_succ_apply, Function.iterate_one, MvPolynomial.pderiv_X]
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij]
    exact ⟨m + 2, derivation_lnd_mul _ hm hj⟩

private lemma lnd_kernel_factorally_closed {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [Algebra ℂ A] (E : Derivation ℂ A A) (hE : ∀ a : A, ∃ m : ℕ, (⇑E)^[m] a = 0)
    {u v : A} (hu : u ≠ 0) (hv : v ≠ 0) (huv : E (u * v) = 0) :
    E u = 0 ∧ E v = 0 := by
  classical
  have hmax : ∀ x : A, x ≠ 0 → ∃ a : ℕ, (⇑E)^[a] x ≠ 0 ∧ (⇑E)^[a + 1] x = 0 := by
    intro x hx
    let m := Nat.find (hE x)
    have hm : (⇑E)^[m] x = 0 := Nat.find_spec (hE x)
    have hm0 : m ≠ 0 := by
      intro h0
      rw [h0] at hm
      exact hx hm
    refine ⟨m - 1, ?_, ?_⟩
    · exact Nat.find_min (hE x) (Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.one_pos)
    · rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]
  obtain ⟨a, ha_ne, ha_z⟩ := hmax u hu
  obtain ⟨b, hb_ne, hb_z⟩ := hmax v hv
  have hsum : (⇑E)^[a + b] (u * v) = ((a + b).choose a) • ((⇑E)^[a] u * (⇑E)^[b] v) := by
    rw [derivation_iterate_leibniz]
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hka
      by_cases hlt : a < k
      · rw [derivation_iterate_eq_zero_of_le E ha_z hlt, zero_mul, smul_zero]
      · have hgt : b + 1 ≤ a + b - k := by omega
        rw [derivation_iterate_eq_zero_of_le E hb_z hgt, mul_zero, smul_zero]
    · intro ha_not
      exact absurd (Finset.mem_range.mpr (by omega)) ha_not
  have hne : (⇑E)^[a + b] (u * v) ≠ 0 := by
    rw [hsum, nsmul_eq_mul]
    refine mul_ne_zero ?_ (mul_ne_zero ha_ne hb_ne)
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (Nat.le_add_right a b)))
  have hab : a + b = 0 := by
    by_contra hpos
    have h1 : 1 ≤ a + b := Nat.pos_of_ne_zero hpos
    have hz : (⇑E)^[a + b] (u * v) = 0 := by
      have h1' : (⇑E)^[1] (u * v) = 0 := huv
      exact derivation_iterate_eq_zero_of_le E h1' h1
    exact hne hz
  have ha0 : a = 0 := by omega
  have hb0 : b = 0 := by omega
  rw [ha0] at ha_z
  rw [hb0] at hb_z
  exact ⟨ha_z, hb_z⟩

private lemma mvPoly_not_pir : ¬ IsPrincipalIdealRing (MvPolynomial (Fin 4) ℂ) := by
  intro hpir
  let I : Ideal (MvPolynomial (Fin 4) ℂ) :=
    Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 4) ℂ))
  have hI : I.IsPrincipal := hpir.principal I
  let g := hI.generator
  have hg_span : I = Ideal.span {g} := hI.span_singleton_generator.symm
  have hX0 : MvPolynomial.X 0 ∈ Ideal.span {g} := by
    rw [← hg_span]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hX1 : MvPolynomial.X 1 ∈ Ideal.span {g} := by
    rw [← hg_span]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  obtain ⟨q0, hq0⟩ := Ideal.mem_span_singleton.mp hX0
  obtain ⟨q1, hq1⟩ := Ideal.mem_span_singleton.mp hX1
  let ψ : MvPolynomial (Fin 4) ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin 3) ℂ) :=
    MvPolynomial.finSuccEquiv ℂ 3
  have hψX0 : ψ (MvPolynomial.X 0) = Polynomial.X := by
    simp [ψ, MvPolynomial.finSuccEquiv_X_zero]
  have hψX1 : ψ (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) := by
    have h1 : (1 : Fin 4) = Fin.succ (0 : Fin 3) := rfl
    rw [h1]
    exact MvPolynomial.finSuccEquiv_X_succ
  have hq1' : Polynomial.C (MvPolynomial.X (0 : Fin 3)) = ψ g * ψ q1 := by
    rw [← hψX1, hq1, map_mul]
  have hq0' : (Polynomial.X : Polynomial (MvPolynomial (Fin 3) ℂ)) = ψ g * ψ q0 := by
    rw [← hψX0, hq0, map_mul]
  have hψg_ne : ψ g ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hq0'
    exact Polynomial.X_ne_zero hq0'
  have hψq1_ne : ψ q1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq1'
    exact MvPolynomial.X_ne_zero (0 : Fin 3) (Polynomial.C_eq_zero.mp hq1')
  have hdeg : (ψ g).natDegree = 0 := by
    have h := congr_arg Polynomial.natDegree hq1'
    rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hψg_ne hψq1_ne] at h
    omega
  have hψg_eq : ψ g = Polynomial.C ((ψ g).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have hunit_coeff : IsUnit ((ψ g).coeff 0) := by
    have h1 := congr_arg (fun p => p.coeff 1) hq0'
    rw [hψg_eq, Polynomial.coeff_X_one, Polynomial.coeff_C_mul] at h1
    exact isUnit_iff_exists_inv.mpr ⟨(ψ q0).coeff 1, h1.symm⟩
  have hunit_ψg : IsUnit (ψ g) := by
    rw [hψg_eq]
    exact hunit_coeff.map Polynomial.C
  have hunit_g : IsUnit g := by
    have h := hunit_ψg.map ψ.symm.toRingHom
    simpa using h
  have h1_mem : (1 : MvPolynomial (Fin 4) ℂ) ∈ I := by
    rw [hg_span, Ideal.mem_span_singleton]
    exact hunit_g.dvd
  have hev : MvPolynomial.eval (0 : Fin 4 → ℂ) (1 : MvPolynomial (Fin 4) ℂ) = 0 := by
    have hle : I ≤ RingHom.ker (MvPolynomial.eval (0 : Fin 4 → ℂ)) := by
      rw [Ideal.span_le]
      intro f hf
      rcases hf with rfl | rfl <;> simp [RingHom.mem_ker]
    exact hle h1_mem
  simp at hev

private lemma mvPoly_eq_C_of_pderiv_eq_zero {f : MvPolynomial (Fin 4) ℂ}
    (hf : ∀ i : Fin 4, MvPolynomial.pderiv i f = 0) :
    f = MvPolynomial.C (f.coeff 0) := by
  ext s
  by_cases hs : s = 0
  · subst hs; simp
  · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hs)]
    obtain ⟨i, hi⟩ : ∃ i : Fin 4, s i ≠ 0 := by
      by_contra h
      push Not at h
      exact hs (Finsupp.ext h)
    let t : Fin 4 →₀ ℕ := s - Finsupp.single i 1
    have hts : t + Finsupp.single i 1 = s := by
      ext j
      simp only [t, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      by_cases hji : i = j
      · subst hji; simp; omega
      · simp [hji]
    have hti : t i + 1 = s i := by
      have := congr_arg (fun u : Fin 4 →₀ ℕ => u i) hts
      simpa using this
    have hcoeff := congr_arg (fun p => MvPolynomial.coeff t p) (hf i)
    rw [MvPolynomial.coeff_pderiv, hts, MvPolynomial.coeff_zero] at hcoeff
    have hne : ((t i + 1 : ℕ) : ℂ) ≠ 0 := by
      rw [hti]
      exact Nat.cast_ne_zero.mpr hi
    exact (mul_eq_zero.mp hcoeff).resolve_right (by simpa [Nat.cast_add] using hne)

private def pullbackDeriv {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (φ : A ≃ₐ[ℂ] B) (D : Derivation ℂ B B) : Derivation ℂ A A where
  toLinearMap := φ.symm.toLinearMap.comp (D.toLinearMap.comp φ.toLinearMap)
  map_one_eq_zero' := by simp
  leibniz' a b := by
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, Derivation.coeFn_coe,
      map_mul, D.leibniz, map_add, smul_eq_mul, AlgEquiv.symm_apply_apply]

private lemma pullbackDeriv_iterate {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A]
    [Algebra ℂ B] (φ : A ≃ₐ[ℂ] B) (D : Derivation ℂ B B) :
    ∀ (m : ℕ) (a : A), (⇑(pullbackDeriv φ D))^[m] a = φ.symm ((⇑D)^[m] (φ a))
  | 0, a => by simp
  | m + 1, a => by
    rw [Function.iterate_succ_apply', pullbackDeriv_iterate φ D m a]
    change φ.symm (D (φ (φ.symm ((⇑D)^[m] (φ a))))) = φ.symm ((⇑D)^[m + 1] (φ a))
    rw [AlgEquiv.apply_symm_apply, ← Function.iterate_succ_apply' D m (φ a)]

private noncomputable def coeffDeriv {A : Type*} [CommRing A] [Algebra ℂ A]
    (D : Derivation ℂ (Polynomial A) (Polynomial A)) (e : ℕ) : Derivation ℂ A A where
  toLinearMap :=
    { toFun := fun a => (D (C a)).coeff e
      map_add' := fun a b => by simp [map_add]
      map_smul' := fun c a => by
        have hC : C (c • a) = c • C a := by
          rw [Algebra.smul_def, Algebra.smul_def, map_mul]; rfl
        rw [RingHom.id_apply, hC, D.map_smul, Polynomial.coeff_smul] }
  map_one_eq_zero' := by simp
  leibniz' a b := by
    change (D (C (a * b))).coeff e = a • (D (C b)).coeff e + b • (D (C a)).coeff e
    rw [map_mul, D.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]

private noncomputable def mapDerivPoly {A : Type*} [CommRing A] [Algebra ℂ A]
    (δ : Derivation ℂ A A) :
    Derivation ℂ (Polynomial A) (Polynomial A) where
  toLinearMap :=
    { toFun := fun p => ∑ k ∈ p.support, C (δ (p.coeff k)) * X ^ k
      map_add' := fun p q => by
        ext n
        have hcoeff : ∀ r : Polynomial A,
            (∑ k ∈ r.support, C (δ (r.coeff k)) * X ^ k).coeff n = δ (r.coeff n) := by
          intro r
          rw [Polynomial.finsetSum_coeff]
          by_cases hn : n ∈ r.support
          · rw [Finset.sum_eq_single n]
            · simp
            · intro k _ hkn
              rw [Polynomial.coeff_C_mul_X_pow, if_neg hkn.symm]
            · intro h; exact absurd hn h
          · rw [Finset.sum_eq_zero]
            · rw [Polynomial.notMem_support_iff.mp hn, map_zero]
            · intro k hk
              rw [Polynomial.coeff_C_mul_X_pow, if_neg]
              intro h; subst h; exact hn hk
        rw [Polynomial.coeff_add, hcoeff, hcoeff, hcoeff, Polynomial.coeff_add, map_add]
      map_smul' := fun c p => by
        ext n
        have hcoeff : ∀ r : Polynomial A,
            (∑ k ∈ r.support, C (δ (r.coeff k)) * X ^ k).coeff n = δ (r.coeff n) := by
          intro r
          rw [Polynomial.finsetSum_coeff]
          by_cases hn : n ∈ r.support
          · rw [Finset.sum_eq_single n]
            · simp
            · intro k _ hkn
              rw [Polynomial.coeff_C_mul_X_pow, if_neg hkn.symm]
            · intro h; exact absurd hn h
          · rw [Finset.sum_eq_zero]
            · rw [Polynomial.notMem_support_iff.mp hn, map_zero]
            · intro k hk
              rw [Polynomial.coeff_C_mul_X_pow, if_neg]
              intro h; subst h; exact hn hk
        rw [RingHom.id_apply, Polynomial.coeff_smul, hcoeff, hcoeff, Polynomial.coeff_smul,
          δ.map_smul] }
  map_one_eq_zero' := by
    ext n
    change (∑ k ∈ (1 : Polynomial A).support, C (δ ((1 : Polynomial A).coeff k)) * X ^ k).coeff n =
      (0 : Polynomial A).coeff n
    rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = 0
    · subst hk; simp
    · simp [Polynomial.coeff_one, hk]
  leibniz' p q := by
    have hcoeff : ∀ r : Polynomial A, ∀ n : ℕ,
        (∑ k ∈ r.support, C (δ (r.coeff k)) * X ^ k).coeff n = δ (r.coeff n) := by
      intro r n
      rw [Polynomial.finsetSum_coeff]
      by_cases hn : n ∈ r.support
      · rw [Finset.sum_eq_single n]
        · simp
        · intro k _ hkn
          rw [Polynomial.coeff_C_mul_X_pow, if_neg hkn.symm]
        · intro h; exact absurd hn h
      · rw [Finset.sum_eq_zero]
        · rw [Polynomial.notMem_support_iff.mp hn, map_zero]
        · intro k hk
          rw [Polynomial.coeff_C_mul_X_pow, if_neg]
          intro h; subst h; exact hn hk
    ext n
    change (∑ k ∈ (p * q).support, C (δ ((p * q).coeff k)) * X ^ k).coeff n =
      (p * (∑ k ∈ q.support, C (δ (q.coeff k)) * X ^ k) +
       q * (∑ k ∈ p.support, C (δ (p.coeff k)) * X ^ k)).coeff n
    rw [hcoeff, Polynomial.coeff_mul, map_sum, Polynomial.coeff_add,
      Polynomial.coeff_mul, Polynomial.coeff_mul]
    have hsplit' :
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, δ (p.coeff x.1 * q.coeff x.2) =
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, p.coeff x.1 * δ (q.coeff x.2) +
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, q.coeff x.2 * δ (p.coeff x.1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [δ.leibniz, smul_eq_mul, smul_eq_mul]
    rw [hsplit']
    congr 1
    · refine Finset.sum_congr rfl fun x _ => by rw [hcoeff]
    · trans (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, q.coeff x.1 * δ (p.coeff x.2))
      · exact Finset.Nat.sum_antidiagonal_swap (f := fun x : ℕ × ℕ => q.coeff x.1 * δ (p.coeff x.2))
      · refine Finset.sum_congr rfl fun x _ => by rw [hcoeff]

private lemma mapDerivPoly_coeff {A : Type*} [CommRing A] [Algebra ℂ A]
    (δ : Derivation ℂ A A) (p : Polynomial A) (n : ℕ) :
    (mapDerivPoly δ p).coeff n = δ (p.coeff n) := by
  change (∑ k ∈ p.support, C (δ (p.coeff k)) * X ^ k).coeff n = δ (p.coeff n)
  rw [Polynomial.finsetSum_coeff]
  by_cases hn : n ∈ p.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn
      rw [Polynomial.coeff_C_mul_X_pow, if_neg hkn.symm]
    · intro h; exact absurd hn h
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.notMem_support_iff.mp hn, map_zero]
    · intro k hk
      rw [Polynomial.coeff_C_mul_X_pow, if_neg]
      intro h; subst h; exact hn hk

private noncomputable def polyDerivC {A : Type*} [CommRing A] [Algebra ℂ A] :
    Derivation ℂ (Polynomial A) (Polynomial A) where
  toLinearMap :=
    { toFun := Polynomial.derivative
      map_add' := fun p q => Polynomial.derivative_add
      map_smul' := fun c p => by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
        have h : algebraMap ℂ (Polynomial A) c = C (algebraMap ℂ A c) := rfl
        rw [h, Polynomial.derivative_C_mul] }
  map_one_eq_zero' := Polynomial.derivative_one
  leibniz' p q := by
    change Polynomial.derivative (p * q) =
      p • Polynomial.derivative q + q • Polynomial.derivative p
    rw [Polynomial.derivative_mul, smul_eq_mul, smul_eq_mul, mul_comm p.derivative q, add_comm]

end OMA.P_zariski_cancellation_affine_three_space_R1_H3

open OMA.P_zariski_cancellation_affine_three_space_R1_H3 in
theorem OMA.solution : OMA.R_zariski_cancellation_affine_three_space_R1.H3 := by
  intro A _ _ ⟨φ⟩ hrigid
  -- Basic domain and CharZero instances on Polynomial A and A
  have : IsDomain (Polynomial A) := Function.Injective.isDomain φ.toRingHom φ.injective
  have : IsDomain A := Polynomial.C_injective.isDomain Polynomial.C
  have : CharZero (Polynomial A) :=
    ⟨fun m n h => by
      have h' := congr_arg φ h
      simp only [map_natCast] at h'
      exact Nat.cast_injective h'⟩
  have : CharZero A :=
    ⟨fun m n h => by
      have h' := congr_arg (Polynomial.C : A → Polynomial A) h
      simp only [map_natCast] at h'
      exact Nat.cast_injective h'⟩
  -- Pull back the 4 partial derivatives to LNDs on Polynomial A
  let D : Fin 4 → Derivation ℂ (Polynomial A) (Polynomial A) :=
    fun i => pullbackDeriv φ (MvPolynomial.pderiv i)
  have hD_lnd : ∀ (i : Fin 4) (p : Polynomial A), ∃ m : ℕ, (⇑(D i))^[m] p = 0 := by
    intro i p
    obtain ⟨m, hm⟩ := pderiv_lnd i (φ p)
    refine ⟨m, ?_⟩
    rw [pullbackDeriv_iterate, hm, map_zero]
  by_cases hconst : ∀ (i : Fin 4) (a : A), D i (C a) = 0
  · -- Case 1: every φ (C a) has all partial derivatives 0, so A ≃ ℂ, contradicting mvPoly_not_pir
    have hsurj : Function.Surjective (algebraMap ℂ A) := by
      intro a
      have hpderiv : ∀ i : Fin 4, MvPolynomial.pderiv i (φ (C a)) = 0 := by
        intro i
        have h : φ (D i (C a)) = φ 0 := congr_arg φ (hconst i a)
        have hD : D i (C a) = φ.symm (MvPolynomial.pderiv i (φ (C a))) := rfl
        rw [hD, AlgEquiv.apply_symm_apply, map_zero] at h
        exact h
      have hC := mvPoly_eq_C_of_pderiv_eq_zero hpderiv
      refine ⟨(φ (C a)).coeff 0, ?_⟩
      apply Polynomial.C_injective
      apply φ.injective
      have hmap : φ (C (algebraMap ℂ A ((φ (C a)).coeff 0))) =
          MvPolynomial.C ((φ (C a)).coeff 0) := by
        have h1 : C (algebraMap ℂ A ((φ (C a)).coeff 0)) =
            algebraMap ℂ (Polynomial A) ((φ (C a)).coeff 0) := rfl
        rw [h1, φ.commutes]
        rfl
      rw [hmap, ← hC]
    have hinj : Function.Injective (algebraMap ℂ A) := (algebraMap ℂ A).injective
    let eCA : ℂ ≃ₐ[ℂ] A := AlgEquiv.ofBijective (Algebra.ofId ℂ A) ⟨hinj, hsurj⟩
    let ePoly : Polynomial ℂ ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
      (Polynomial.mapAlgEquiv eCA).trans φ
    have hpir : IsPrincipalIdealRing (MvPolynomial (Fin 4) ℂ) :=
      IsPrincipalIdealRing.of_surjective ePoly.toRingHom ePoly.surjective
    exact mvPoly_not_pir hpir
  · -- Case 2: some D i does not kill all C a
    push Not at hconst
    obtain ⟨i₀, a₀, ha₀_ne⟩ := hconst
    let Di := D i₀
    have hDi_lnd : ∀ p : Polynomial A, ∃ m : ℕ, (⇑Di)^[m] p = 0 := hD_lnd i₀
    -- Show A is finitely generated over ℂ via eval 0 ∘ φ.symm
    let ev0 : Polynomial A →ₐ[ℂ] A :=
      { toRingHom := Polynomial.evalRingHom 0
        commutes' := fun c => by
          change (C (algebraMap ℂ A c)).eval 0 = algebraMap ℂ A c
          simp }
    let π : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] A := ev0.comp φ.symm.toAlgHom
    let g : Fin 4 → A := fun j => π (MvPolynomial.X j)
    have hgen : ∀ a : A, a ∈ Algebra.adjoin ℂ (Set.range g) := by
      intro a
      have ha : π (φ (C a)) = a := by
        simp [π, ev0]
      rw [← ha]
      induction (φ (C a)) using MvPolynomial.induction_on with
      | C c =>
        have : π (MvPolynomial.C c) = algebraMap ℂ A c := by
          have : MvPolynomial.C c = algebraMap ℂ (MvPolynomial (Fin 4) ℂ) c := rfl
          rw [this, π.commutes]
        rw [this]
        exact Subalgebra.algebraMap_mem _ c
      | add p q hp hq =>
        rw [map_add]
        exact Subalgebra.add_mem _ hp hq
      | mul_X p j hp =>
        rw [map_mul]
        exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨j, rfl⟩)
    -- Bound natDegree (Di (C a)) uniformly by d
    let d : ℕ := Finset.univ.sup (fun j : Fin 4 => (Di (C (g j))).natDegree)
    have hdeg_C : ∀ a : A, (Di (C a)).natDegree ≤ d := by
      intro a
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ (hgen a)
      · rintro _ ⟨j, rfl⟩
        exact Finset.le_sup (f := fun j : Fin 4 => (Di (C (g j))).natDegree) (Finset.mem_univ j)
      · intro c
        have h : C (algebraMap ℂ A c) = algebraMap ℂ (Polynomial A) c := rfl
        rw [h, Di.map_algebraMap, Polynomial.natDegree_zero]
        exact Nat.zero_le d
      · intro x y _ _ hx hy
        rw [map_add, map_add]
        exact (Polynomial.natDegree_add_le _ _).trans (max_le hx hy)
      · intro x y _ _ hx hy
        rw [map_mul, Di.leibniz, smul_eq_mul, smul_eq_mul]
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact (Polynomial.natDegree_C_mul_le x _).trans hy
        · exact (Polynomial.natDegree_C_mul_le y _).trans hx
    -- Show there exists a₁ with (Di (C a₁)).coeff d ≠ 0
    have hex_d : ∃ a₁ : A, (Di (C a₁)).coeff d ≠ 0 := by
      by_cases hd0 : d = 0
      · refine ⟨a₀, ?_⟩
        intro h0
        have hle := hdeg_C a₀
        rw [hd0, Nat.le_zero] at hle
        have hEq := Polynomial.eq_C_of_natDegree_eq_zero hle
        rw [hd0] at h0
        rw [h0, map_zero] at hEq
        exact ha₀_ne hEq
      · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          (fun j : Fin 4 => (Di (C (g j))).natDegree)
        refine ⟨g j₀, ?_⟩
        have hne : Di (C (g j₀)) ≠ 0 := by
          intro h0
          rw [h0, Polynomial.natDegree_zero] at hj₀
          exact hd0 hj₀
        have : (Di (C (g j₀))).coeff d = (Di (C (g j₀))).leadingCoeff := by
          rw [Polynomial.leadingCoeff, ← hj₀]
        rw [this]
        exact Polynomial.leadingCoeff_ne_zero.mpr hne
    -- Define e = max d ((Di X).natDegree - 1) and top-degree homogeneous derivation E
    let e : ℕ := max d ((Di X).natDegree - 1)
    have hde : d ≤ e := le_max_left _ _
    have hdeg_X : (Di X).natDegree ≤ e + 1 := by
      have : (Di X).natDegree - 1 ≤ e := le_max_right _ _
      omega
    let δ : Derivation ℂ A A := coeffDeriv Di e
    let cX : A := (Di X).coeff (e + 1)
    let E : Derivation ℂ (Polynomial A) (Polynomial A) :=
      (X : Polynomial A) ^ e • mapDerivPoly δ +
      (C cX * (X : Polynomial A) ^ (e + 1)) • polyDerivC
    -- Explicit action of E on monomials C a * X^k
    have hE_mon : ∀ (a : A) (k : ℕ),
        E (C a * X ^ k) = C (δ a + (k : A) * a * cX) * X ^ (k + e) := by
      intro a k
      have h1 : mapDerivPoly δ (C a * X ^ k) = C (δ a) * X ^ k := by
        ext n
        rw [mapDerivPoly_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
        split_ifs <;> simp
      have h2 : polyDerivC (C a * X ^ k) = C ((k : A) * a) * X ^ (k - 1) := by
        change Polynomial.derivative (C a * X ^ k) = C ((k : A) * a) * X ^ (k - 1)
        rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
        cases k with
        | zero => simp
        | succ k =>
          simp only [Nat.add_sub_cancel, map_mul, map_natCast]
          ring
      change X ^ e * mapDerivPoly δ (C a * X ^ k) +
          (C cX * X ^ (e + 1)) * polyDerivC (C a * X ^ k) =
          C (δ a + (k : A) * a * cX) * X ^ (k + e)
      rw [h1, h2]
      cases k with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, add_zero, map_zero, mul_zero, zero_add, pow_zero,
          mul_one]
        ring
      | succ k =>
        simp only [Nat.add_sub_cancel, map_add, map_mul]
        have hpow : (X : Polynomial A) ^ (e + 1) * X ^ k = X ^ (k + 1 + e) := by
          rw [← pow_add]; congr 1; omega
        have hpow2 : (X : Polynomial A) ^ e * X ^ (k + 1) = X ^ (k + 1 + e) := by
          rw [← pow_add]; congr 1; omega
        calc
          X ^ e * (C (δ a) * X ^ (k + 1)) +
              C cX * X ^ (e + 1) * (C ((k + 1 : ℕ) : A) * C a * X ^ k)
              = C (δ a) * (X ^ e * X ^ (k + 1)) +
                C ((k + 1 : ℕ) : A) * C a * C cX * (X ^ (e + 1) * X ^ k) := by ring
          _ = C (δ a) * X ^ (k + 1 + e) +
                C ((k + 1 : ℕ) : A) * C a * C cX * X ^ (k + 1 + e) := by rw [hpow, hpow2]
          _ = (C (δ a) + C ((k + 1 : ℕ) : A) * C a * C cX) * X ^ (k + 1 + e) := by ring
    -- Degree bound and top coefficient of Di on monomials
    have hDi_mon : ∀ (a : A) (k : ℕ),
        (Di (C a * X ^ k)).natDegree ≤ k + e ∧
        (Di (C a * X ^ k)).coeff (k + e) = δ a + (k : A) * a * cX := by
      intro a k
      rw [Di.leibniz, smul_eq_mul, smul_eq_mul, Di.leibniz_pow, smul_eq_mul]
      have hdeg1 : (C a * (k • (X ^ (k - 1) * Di X))).natDegree ≤ k + e := by
        cases k with
        | zero => simp
        | succ k =>
          simp only [Nat.add_sub_cancel]
          have h1 : (C a * ((k + 1) • (X ^ k * Di X))).natDegree ≤
              ((k + 1) • (X ^ k * Di X)).natDegree := Polynomial.natDegree_C_mul_le a _
          have h2 : ((k + 1) • (X ^ k * Di X)).natDegree ≤ (X ^ k * Di X).natDegree := by
            rw [nsmul_eq_mul, show ((k + 1 : ℕ) : Polynomial A) = C ((k + 1 : ℕ) : A) by simp]
            exact Polynomial.natDegree_C_mul_le _ _
          have h3 : (X ^ k * Di X).natDegree ≤ k + (e + 1) := by
            calc (X ^ k * Di X).natDegree
                ≤ (X ^ k).natDegree + (Di X).natDegree := Polynomial.natDegree_mul_le
              _ ≤ k + (e + 1) := Nat.add_le_add (Polynomial.natDegree_X_pow_le k) hdeg_X
          omega
      have hdeg2 : (X ^ k * Di (C a)).natDegree ≤ k + e := by
        calc (X ^ k * Di (C a)).natDegree
            ≤ (X ^ k).natDegree + (Di (C a)).natDegree := Polynomial.natDegree_mul_le
          _ ≤ k + e := Nat.add_le_add (Polynomial.natDegree_X_pow_le k) ((hdeg_C a).trans hde)
      constructor
      · exact (Polynomial.natDegree_add_le _ _).trans (max_le hdeg1 hdeg2)
      · rw [Polynomial.coeff_add, add_comm]
        have hterm2 : (X ^ k * Di (C a)).coeff (k + e) = δ a := by
          rw [Nat.add_comm k e, Polynomial.coeff_X_pow_mul]
          rfl
        have hterm1 : (C a * (k • (X ^ (k - 1) * Di X))).coeff (k + e) = (k : A) * a * cX := by
          cases k with
          | zero => simp
          | succ k =>
            simp only [Nat.add_sub_cancel, nsmul_eq_mul,
              show ((k + 1 : ℕ) : Polynomial A) = C ((k + 1 : ℕ) : A) by simp]
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
            have hke : k + 1 + e = (e + 1) + k := by omega
            rw [hke, Polynomial.coeff_X_pow_mul]
            simp only [cX]
            ring
        rw [hterm2, hterm1]
    -- Degree bound and top coefficient of Di on ANY polynomial p with natDegree ≤ n
    have hDi_poly : ∀ (p : Polynomial A) (n : ℕ), p.natDegree ≤ n →
        (Di p).natDegree ≤ n + e ∧
        (Di p).coeff (n + e) = δ (p.coeff n) + (n : A) * p.coeff n * cX := by
      intro p n hpn
      have hp_eq : p = ∑ k ∈ Finset.range (n + 1), C (p.coeff k) * X ^ k :=
        Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hpn)
      have hDip : Di p = ∑ k ∈ Finset.range (n + 1), Di (C (p.coeff k) * X ^ k) := by
        conv_lhs => rw [hp_eq]
        exact map_sum Di _ _
      rw [hDip]
      constructor
      · refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun k hk => ?_⟩
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact (hDi_mon (p.coeff k) k).1.trans (Nat.add_le_add_right hkn e)
      · rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single n]
        · exact (hDi_mon (p.coeff n) n).2
        · intro k hk hkn
          have hlt : k < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkn
          exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (Nat.lt_of_le_of_lt (hDi_mon (p.coeff k) k).1 (by omega))
        · intro hn
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn
    -- Induction on m: E^[m] (C a * X^k) = C b * X^(k + m*e) and agrees with top coeff of Di^[m]
    have hiter : ∀ (a : A) (k m : ℕ),
        ∃ b : A, (⇑E)^[m] (C a * X ^ k) = C b * X ^ (k + m * e) ∧
          ((⇑Di)^[m] (C a * X ^ k)).natDegree ≤ k + m * e ∧
          ((⇑Di)^[m] (C a * X ^ k)).coeff (k + m * e) = b := by
      intro a k m
      induction m with
      | zero =>
        refine ⟨a, by simp, ?_, by simp⟩
        calc (C a * X ^ k).natDegree
            ≤ (X ^ k).natDegree := Polynomial.natDegree_C_mul_le a _
          _ ≤ k := Polynomial.natDegree_X_pow_le k
          _ = k + 0 * e := by simp
      | succ m ih =>
        obtain ⟨b, hEb, hdeg_m, hcoeff_m⟩ := ih
        let n := k + m * e
        have hstep := hDi_poly ((⇑Di)^[m] (C a * X ^ k)) n hdeg_m
        refine ⟨δ b + (n : A) * b * cX, ?_, ?_, ?_⟩
        · rw [Function.iterate_succ_apply', hEb, hE_mon]
          congr 2; ring
        · rw [Function.iterate_succ_apply']
          have h1 : n + e = k + (m + 1) * e := by ring
          rw [← h1]
          exact hstep.1
        · rw [Function.iterate_succ_apply']
          have h1 : n + e = k + (m + 1) * e := by ring
          rw [← h1, hstep.2, hcoeff_m]
    -- Conclude E is locally nilpotent on Polynomial A
    have hE_lnd_mon : ∀ (a : A) (k : ℕ), ∃ m : ℕ, (⇑E)^[m] (C a * X ^ k) = 0 := by
      intro a k
      obtain ⟨m, hm⟩ := hDi_lnd (C a * X ^ k)
      obtain ⟨b, hEb, _, hcoeff⟩ := hiter a k m
      have hb0 : b = 0 := by
        rw [← hcoeff, hm, Polynomial.coeff_zero]
      exact ⟨m, by rw [hEb, hb0, map_zero, zero_mul]⟩
    have hE_lnd : ∀ p : Polynomial A, ∃ m : ℕ, (⇑E)^[m] p = 0 := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        obtain ⟨m, hm⟩ := hp
        obtain ⟨n, hn⟩ := hq
        refine ⟨max m n, ?_⟩
        rw [derivation_iterate_add,
          derivation_iterate_eq_zero_of_le E hm (le_max_left m n),
          derivation_iterate_eq_zero_of_le E hn (le_max_right m n), add_zero]
      | monomial k a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        exact hE_lnd_mon a k
    -- Prove cX = 0 using factorally-closed kernel of E
    have hcX : cX = 0 := by
      by_contra hcX_ne
      have hEX : E X = C cX * X ^ (e + 1) := by
        have h := hE_mon 1 1
        simp only [map_one, one_mul, pow_one, Nat.cast_one] at h
        rw [δ.map_one_eq_zero, zero_add] at h
        rw [h]
        congr 1; ring
      have hEX_ne : E X ≠ 0 := by
        rw [hEX]
        exact mul_ne_zero (Polynomial.C_ne_zero.mpr hcX_ne) (pow_ne_zero _ Polynomial.X_ne_zero)
      classical
      let m := Nat.find (hE_lnd X)
      have hm_z : (⇑E)^[m] X = 0 := Nat.find_spec (hE_lnd X)
      have hm_ge2 : 2 ≤ m := by
        by_contra hlt
        interval_cases m
        · exact Polynomial.X_ne_zero hm_z
        · exact hEX_ne hm_z
      have hm1_ne : (⇑E)^[m - 1] X ≠ 0 :=
        Nat.find_min (hE_lnd X) (by omega)
      have hEm1_z : E ((⇑E)^[m - 1] X) = 0 := by
        rw [← Function.iterate_succ_apply' E (m - 1) X, Nat.succ_eq_add_one,
          Nat.sub_add_cancel (by omega)]
        exact hm_z
      obtain ⟨b, hEb, _, _⟩ := hiter 1 1 (m - 1)
      simp only [map_one, one_mul, pow_one] at hEb
      have hfac : (⇑E)^[m - 1] X = (C b * X ^ ((m - 1) * e)) * X := by
        rw [hEb]
        have hpow : (X : Polynomial A) ^ (1 + (m - 1) * e) = X ^ ((m - 1) * e) * X := by
          rw [add_comm, pow_succ]
        rw [hpow, mul_assoc]
      have hfac_ne : C b * X ^ ((m - 1) * e) ≠ 0 := by
        intro h0
        rw [hfac, h0, zero_mul] at hm1_ne
        exact hm1_ne rfl
      rw [hfac] at hEm1_z
      exact hEX_ne (lnd_kernel_factorally_closed E hE_lnd hfac_ne Polynomial.X_ne_zero hEm1_z).2
    -- Since cX = 0, e = d and δ is a nonzero LND on A!
    have hed : e = d := by
      by_contra hne
      have hgt : d < (Di X).natDegree - 1 := by
        have : e = max d ((Di X).natDegree - 1) := rfl
        omega
      have he_eq : e = (Di X).natDegree - 1 := max_eq_right (Nat.le_of_lt hgt)
      have hpos : 0 < (Di X).natDegree := by omega
      have hneX : Di X ≠ 0 := by
        intro h0
        rw [h0, Polynomial.natDegree_zero] at hpos
        exact Nat.lt_irrefl 0 hpos
      have he1 : e + 1 = (Di X).natDegree := by omega
      have hcX_lead : cX = (Di X).leadingCoeff := by
        change (Di X).coeff (e + 1) = (Di X).coeff (Di X).natDegree
        rw [he1]
      rw [hcX_lead] at hcX
      exact Polynomial.leadingCoeff_ne_zero.mpr hneX hcX
    -- Show E^[m] (C a) = C (δ^[m] a) * X^(m * e) when cX = 0
    have hE_C_iter : ∀ (m : ℕ) (a : A), (⇑E)^[m] (C a) = C ((⇑δ)^[m] a) * X ^ (m * e) := by
      intro m a
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, hE_mon, hcX]
        simp only [mul_zero, add_zero, Function.iterate_succ_apply']
        congr 2; ring
    have hδ_lnd : ∀ a : A, ∃ m : ℕ, (⇑δ)^[m] a = 0 := by
      intro a
      obtain ⟨m, hm⟩ := hE_lnd (C a)
      rw [hE_C_iter] at hm
      have hC0 : C ((⇑δ)^[m] a) = 0 :=
        (mul_eq_zero.mp hm).resolve_right (pow_ne_zero _ Polynomial.X_ne_zero)
      exact ⟨m, Polynomial.C_eq_zero.mp hC0⟩
    obtain ⟨a₁, ha₁⟩ := hex_d
    have hδ_a₁ : δ a₁ ≠ 0 := by
      change (Di (C a₁)).coeff e ≠ 0
      rwa [hed]
    exact hδ_a₁ (hrigid δ hδ_lnd a₁)

