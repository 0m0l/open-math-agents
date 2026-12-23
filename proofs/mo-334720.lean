import OMAStatements.S_mo_334720

open scoped LaurentSeries Polynomial
open OMA.S_mo_334720

theorem complete_pi_fin {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R] (n : ℕ) :
    IsAdicComplete I (Fin n → R) := by
  rw [← AdicCompletion.of_bijective_iff]
  have hR : Function.Bijective (AdicCompletion.of I R) := AdicCompletion.of_bijective I R
  have key : ∀ x : Fin n → R, AdicCompletion.piEquivFin I n (AdicCompletion.of I (Fin n → R) x) =
      (fun i : Fin n => AdicCompletion.of I R (x i)) := by
    intro x
    rw [AdicCompletion.piEquivFin_apply]
    ext i m
    rfl
  have hcomp : (AdicCompletion.of I (Fin n → R)) =
      (AdicCompletion.piEquivFin I n).symm ∘
        (fun (x : Fin n → R) (i : Fin n) => AdicCompletion.of I R (x i)) := by
    ext x : 1
    simp only [Function.comp]
    rw [← key x]
    exact ((AdicCompletion.piEquivFin I n).symm_apply_apply _).symm
  rw [hcomp]
  refine (LinearEquiv.bijective _).comp ?_
  constructor
  · intro x y hxy
    funext i
    exact hR.1 (congrFun hxy i)
  · intro f
    choose g hg using fun i => hR.2 (f i)
    exact ⟨g, funext hg⟩

theorem complete_of_equiv {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (I : Ideal R)
    [IsAdicComplete I R] (n : ℕ) (e : M ≃ₗ[R] (Fin n → R)) : IsAdicComplete I M := by
  have h := complete_pi_fin I n
  rw [← AdicCompletion.of_bijective_iff] at h ⊢
  have hcomp : AdicCompletion.of I M =
      (AdicCompletion.congr I e).symm ∘ (AdicCompletion.of I (Fin n → R)) ∘ e := by
    ext x : 1
    simp [AdicCompletion.map_of]
  rw [hcomp]
  exact (LinearEquiv.bijective _).comp (h.comp e.bijective)


theorem idem_of_henselian {B : Type*} [CommRing B] [IsDomain B] (J : Ideal B)
    [HenselianRing B J] (e : B ⧸ J) (he : e * e = e) : e = 0 ∨ e = 1 := by
  obtain ⟨a₀, rfl⟩ := Ideal.Quotient.mk_surjective e
  have hmon : ((Polynomial.X : B[X]) ^ 2 - Polynomial.X).Monic := by
    apply Polynomial.monic_X_pow_sub
    simp
  have h1 : ((Polynomial.X : B[X]) ^ 2 - Polynomial.X).eval a₀ ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, map_sub, map_pow]
    rw [sq, he, sub_self]
  have h2 : IsUnit (Ideal.Quotient.mk J
      (((Polynomial.X : B[X]) ^ 2 - Polynomial.X).derivative.eval a₀)) := by
    have hsq : (Ideal.Quotient.mk J ((2 : B) * a₀ - 1)) * (Ideal.Quotient.mk J ((2 : B) * a₀ - 1))
        = 1 := by
      have : Ideal.Quotient.mk J a₀ * Ideal.Quotient.mk J a₀ = Ideal.Quotient.mk J a₀ := he
      simp only [map_sub, map_mul, map_ofNat, map_one]
      linear_combination 4 * this
    have hd : ((Polynomial.X : B[X]) ^ 2 - Polynomial.X).derivative.eval a₀ = 2 * a₀ - 1 := by
      simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one]
      push_cast
      ring
    rw [hd]
    exact isUnit_iff_exists_inv.mpr ⟨_, hsq⟩
  obtain ⟨a, ha, haJ⟩ := HenselianRing.is_henselian _ hmon a₀ h1 h2
  have ha' : a * (a - 1) = 0 := by
    have : a ^ 2 - a = 0 := by simpa using ha
    linear_combination this
  rcases mul_eq_zero.mp ha' with h | h
  · left
    have : a₀ ∈ J := by
      have := J.neg_mem haJ
      simpa [h] using this
    exact (Ideal.Quotient.eq_zero_iff_mem.mpr this)
  · right
    have h' : a = 1 := by linear_combination h
    have : a₀ - 1 ∈ J := by
      have := J.neg_mem haJ
      simpa [h'] using this
    rw [← map_one (Ideal.Quotient.mk J)]
    exact (Ideal.Quotient.eq.mpr (by simpa using this))

theorem artinian_single_max {R : Type*} [CommRing R] [IsArtinianRing R]
    (hidem : ∀ e : R, e * e = e → e = 0 ∨ e = 1) (P1 P2 : Ideal R) [P1.IsMaximal]
    [P2.IsMaximal] : P1 = P2 := by
  classical
  by_contra hne
  let m1 : MaximalSpectrum R := ⟨P1, inferInstance⟩
  let m2 : MaximalSpectrum R := ⟨P2, inferInstance⟩
  have hm : m2 ≠ m1 := fun h => hne (congrArg MaximalSpectrum.asIdeal h).symm
  let eqv := IsArtinianRing.quotNilradicalEquivPi R
  let g : ∀ I : MaximalSpectrum R, R ⧸ I.asIdeal := fun I => if I = m1 then 0 else 1
  have hg : g * g = g := by
    funext I
    by_cases h : I = m1 <;> simp [g, h]
  have hidg : IsIdempotentElem (eqv.symm g) := by
    show eqv.symm g * eqv.symm g = eqv.symm g
    rw [← map_mul, hg]
  have hker : ∀ x ∈ RingHom.ker (Ideal.Quotient.mk (nilradical R)), IsNilpotent x := by
    intro x hx
    rw [Ideal.mk_ker] at hx
    exact hx
  obtain ⟨e', he', hee⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent
    (Ideal.Quotient.mk (nilradical R)) hker (eqv.symm g)
    (by obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (eqv.symm g); exact ⟨x, hx⟩) hidg
  rcases hidem e' he' with h0 | h1
  · rw [h0, map_zero] at hee
    have := congrArg (fun y => eqv y m2) hee
    simp only [AlgEquiv.apply_symm_apply] at this
    have h2 : g m2 = 1 := by simp [g, hm]
    rw [h2] at this
    simp at this
  · rw [h1, map_one] at hee
    have := congrArg (fun y => eqv y m1) hee
    simp only [AlgEquiv.apply_symm_apply] at this
    have h2 : g m1 = 0 := by simp [g]
    rw [h2] at this
    simp at this

theorem isLocalRing_of_henselian {B : Type*} [CommRing B] [IsDomain B] (J : Ideal B)
    [HenselianRing B J] [IsArtinianRing (B ⧸ J)] : IsLocalRing B := by
  have hid := idem_of_henselian J
  have hmax : ∀ M : Ideal B, M.IsMaximal → J ≤ M := by
    intro M hM
    have := HenselianRing.jac (R := B) (I := J)
    exact this.trans (sInf_le ⟨bot_le, hM⟩)
  apply IsLocalRing.of_unique_max_ideal
  obtain ⟨M, hM⟩ := Ideal.exists_maximal B
  refine ⟨M, hM, fun N hN => ?_⟩
  have hkerM : RingHom.ker (Ideal.Quotient.mk J) ≤ M := by
    rw [Ideal.mk_ker]; exact hmax M hM
  have hkerN : RingHom.ker (Ideal.Quotient.mk J) ≤ N := by
    rw [Ideal.mk_ker]; exact hmax N hN
  have h1 : (M.map (Ideal.Quotient.mk J)).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective hkerM
  have h2 : (N.map (Ideal.Quotient.mk J)).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective hkerN
  have h3 := artinian_single_max hid (M.map (Ideal.Quotient.mk J)) (N.map (Ideal.Quotient.mk J))
  have h4 := congrArg (Ideal.comap (Ideal.Quotient.mk J)) h3
  rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,
    Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, sup_eq_left.mpr hkerM,
    sup_eq_left.mpr hkerN] at h4
  exact h4.symm


section Gen
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]
  {L : Type*} [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [FiniteDimensional K L] [CharZero K]

include K

omit [IsAdicComplete (IsLocalRing.maximalIdeal A) A] in
theorem B_finite : Module.Finite A (integralClosure A L) :=
  IsIntegralClosure.finite A K L (integralClosure A L)

omit [IsAdicComplete (IsLocalRing.maximalIdeal A) A] in
theorem B_free : Module.Free A (integralClosure A L) := by
  have : Module.IsTorsionFree A L := .trans_faithfulSMul A K L
  exact IsIntegralClosure.module_free A K L (integralClosure A L)

theorem B_complete : IsAdicComplete
    ((IsLocalRing.maximalIdeal A).map (algebraMap A (integralClosure A L)))
    (integralClosure A L) := by
  have := B_finite (A := A) (K := K) (L := L)
  have := B_free (A := A) (K := K) (L := L)
  have h1 : IsAdicComplete (IsLocalRing.maximalIdeal A) (integralClosure A L) :=
    complete_of_equiv _ _ (Module.finBasis A (integralClosure A L)).equivFun
  exact (IsAdicComplete.map_algebraMap_iff (IsLocalRing.maximalIdeal A) (integralClosure A L)).mpr h1

omit [IsAdicComplete (IsLocalRing.maximalIdeal A) A] in
theorem B_artinian : IsArtinianRing (integralClosure A L ⧸
    (IsLocalRing.maximalIdeal A).map (algebraMap A (integralClosure A L))) := by
  have := B_finite (A := A) (K := K) (L := L)
  set J := (IsLocalRing.maximalIdeal A).map (algebraMap A (integralClosure A L)) with hJ
  have hle : IsLocalRing.maximalIdeal A ≤ J.comap (algebraMap A (integralClosure A L)) :=
    Ideal.le_comap_map
  let : Field (A ⧸ IsLocalRing.maximalIdeal A) := Ideal.Quotient.field _
  let : Algebra (A ⧸ IsLocalRing.maximalIdeal A) (integralClosure A L ⧸ J) :=
    Ideal.Quotient.algebraQuotientOfLEComap hle
  have : IsScalarTower A (A ⧸ IsLocalRing.maximalIdeal A) (integralClosure A L ⧸ J) :=
    IsScalarTower.of_algebraMap_eq (fun x => rfl)
  have : Module.Finite A (integralClosure A L ⧸ J) := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ A J).toLinearMap (Ideal.Quotient.mk_surjective)
  have : Module.Finite (A ⧸ IsLocalRing.maximalIdeal A) (integralClosure A L ⧸ J) :=
    Module.Finite.of_restrictScalars_finite A _ _
  exact IsArtinianRing.of_finite (A ⧸ IsLocalRing.maximalIdeal A) _

end Gen

section Gen2
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]
  {L : Type*} [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [FiniteDimensional K L] [CharZero K]

include K

theorem B_henselian : HenselianRing (integralClosure A L)
    ((IsLocalRing.maximalIdeal A).map (algebraMap A (integralClosure A L))) := by
  have := B_complete (A := A) (K := K) (L := L)
  exact IsAdicComplete.henselianRing _ _

theorem B_local : IsLocalRing (integralClosure A L) := by
  have := B_henselian (A := A) (K := K) (L := L)
  have := B_artinian (A := A) (K := K) (L := L)
  exact isLocalRing_of_henselian
    ((IsLocalRing.maximalIdeal A).map (algebraMap A (integralClosure A L)))

theorem B_J_le [IsLocalRing (integralClosure A L)] : (IsLocalRing.maximalIdeal A).map (algebraMap A (integralClosure A L)) ≤
    IsLocalRing.maximalIdeal (integralClosure A L) := by
  have := B_henselian (A := A) (K := K) (L := L)
  have h1 := HenselianRing.jac (R := integralClosure A L)
    (I := (IsLocalRing.maximalIdeal A).map (algebraMap A (integralClosure A L)))
  refine h1.trans ?_
  exact sInf_le ⟨bot_le, inferInstance⟩

theorem B_dvr : IsDiscreteValuationRing (integralClosure A L) := by
  have := B_local (A := A) (K := K) (L := L)
  have hded : IsDedekindDomain (integralClosure A L) := integralClosure.isDedekindDomain A K L
  have hnf : ¬ IsField (integralClosure A L) := by
    intro hF
    have hm : IsLocalRing.maximalIdeal A ≠ ⊥ := by
      intro h
      exact IsDiscreteValuationRing.not_isField A (IsLocalRing.isField_iff_maximalIdeal_eq.mpr h)
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
    have hxB : algebraMap A (integralClosure A L) x ∈
        IsLocalRing.maximalIdeal (integralClosure A L) :=
      B_J_le (A := A) (K := K) (L := L) (Ideal.mem_map_of_mem _ hx)
    have hne : algebraMap A (integralClosure A L) x ≠ 0 := by
      intro h
      apply hx0
      have h1 : algebraMap A L x = 0 := by
        rw [IsScalarTower.algebraMap_apply A (integralClosure A L) L, h, map_zero]
      have h2 : algebraMap K L (algebraMap A K x) = 0 := by
        rw [← IsScalarTower.algebraMap_apply]; exact h1
      have h3 := (map_eq_zero_iff _ (algebraMap K L).injective).mp h2
      exact (map_eq_zero_iff _ (IsFractionRing.injective A K)).mp h3
    let := hF.toField
    exact (IsLocalRing.mem_maximalIdeal _).mp hxB (isUnit_iff_ne_zero.mpr hne)
  exact ((IsDiscreteValuationRing.TFAE (integralClosure A L) hnf).out 2 0).mp hded

end Gen2

section Gen3
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  [IsAlgClosed (IsLocalRing.ResidueField A)]
  {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]
  {L : Type*} [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [FiniteDimensional K L] [CharZero K]

include K

omit [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [IsAlgClosed (IsLocalRing.ResidueField A)] in
theorem B_rank' : Module.finrank A (integralClosure A L) = Module.finrank K L := by
  have : Module.IsTorsionFree A L := .trans_faithfulSMul A K L
  exact IsIntegralClosure.rank A K L (integralClosure A L)

omit [IsDomain A] [IsDiscreteValuationRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  [IsAlgClosed (IsLocalRing.ResidueField A)] [FiniteDimensional K L] [CharZero K] in
theorem A_B_inj : Function.Injective (algebraMap A (integralClosure A L)) := by
  intro x y hxy
  have h1 : algebraMap A L x = algebraMap A L y := by
    rw [IsScalarTower.algebraMap_apply A (integralClosure A L) L, hxy,
      ← IsScalarTower.algebraMap_apply]
  have h2 : algebraMap K L (algebraMap A K x) = algebraMap K L (algebraMap A K y) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]; exact h1
  exact IsFractionRing.injective A K ((algebraMap K L).injective h2)

theorem B_ramification (ϖ : A) (hϖ : Irreducible ϖ) :
    ∃ (π : integralClosure A L) (u : (integralClosure A L)ˣ), Irreducible π ∧
      algebraMap A (integralClosure A L) ϖ = u * π ^ (Module.finrank K L) := by
  have hloc := B_local (A := A) (K := K) (L := L)
  have hdvr := B_dvr (A := A) (K := K) (L := L)
  have hded : IsDedekindDomain (integralClosure A L) := integralClosure.isDedekindDomain A K L
  have hfin := B_finite (A := A) (K := K) (L := L)
  have hfree := B_free (A := A) (K := K) (L := L)
  have hrank := B_rank' (A := A) (K := K) (L := L)
  have hinj := A_B_inj (A := A) (K := K) (L := L)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (integralClosure A L)
  have hne : algebraMap A (integralClosure A L) ϖ ≠ 0 := by
    intro h
    exact hϖ.ne_zero (hinj (by rw [h, map_zero]))
  obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne hπ
  refine ⟨π, u, hπ, ?_⟩
  suffices e = Module.finrank K L by rw [← this]; exact hu
  have hpsp : IsLocalRing.maximalIdeal A = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hmB : IsLocalRing.maximalIdeal (integralClosure A L) = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
  have hmap : (IsLocalRing.maximalIdeal A).map (algebraMap A (integralClosure A L)) =
      IsLocalRing.maximalIdeal (integralClosure A L) ^ e := by
    rw [hpsp, Ideal.map_span, Set.image_singleton, hu, hmB,
      Ideal.span_singleton_mul_left_unit u.isUnit, Ideal.span_singleton_pow]
  have hp0 : IsLocalRing.maximalIdeal A ≠ ⊥ := by
    intro h
    exact IsDiscreteValuationRing.not_isField A (IsLocalRing.isField_iff_maximalIdeal_eq.mpr h)
  have : FaithfulSMul A (integralClosure A L) :=
    (faithfulSMul_iff_algebraMap_injective A _).mpr hinj
  have hs := IsLocalRing.primesOver_eq (R := A) (A := integralClosure A L)
    (p := IsLocalRing.maximalIdeal A) hp0
  have hmem : IsLocalRing.maximalIdeal (integralClosure A L) ∈
      (IsLocalRing.maximalIdeal A).primesOver (integralClosure A L) := by
    rw [hs]; rfl
  have hlies : (IsLocalRing.maximalIdeal (integralClosure A L)).LiesOver
      (IsLocalRing.maximalIdeal A) := hmem.2
  have hm0 : IsLocalRing.maximalIdeal (integralClosure A L) ≠ ⊥ := by
    intro h
    exact IsDiscreteValuationRing.not_isField (integralClosure A L)
      (IsLocalRing.isField_iff_maximalIdeal_eq.mpr h)
  have hmu : ¬ IsUnit (IsLocalRing.maximalIdeal (integralClosure A L)) := by
    rw [Ideal.isUnit_iff]
    exact (inferInstance : (IsLocalRing.maximalIdeal (integralClosure A L)).IsMaximal).ne_top
  have hmapne : (IsLocalRing.maximalIdeal A).map (algebraMap A (integralClosure A L)) ≠ ⊥ := by
    rw [hmap]
    exact pow_ne_zero _ hm0
  have hre : (IsLocalRing.maximalIdeal (integralClosure A L)).ramificationIdx A = e := by
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (IsLocalRing.maximalIdeal A) _ hmapne,
      hmap]
    exact multiplicity_pow_self hm0 hmu e
  have hf : (IsLocalRing.maximalIdeal (integralClosure A L)).inertiaDeg A = 1 := by
    rw [Ideal.inertiaDeg_eq_of_isMaximal (IsLocalRing.maximalIdeal A)
      (IsLocalRing.maximalIdeal (integralClosure A L))]
    let : Field (A ⧸ IsLocalRing.maximalIdeal A) := Ideal.Quotient.field _
    have : IsAlgClosed (A ⧸ IsLocalRing.maximalIdeal A) :=
      inferInstanceAs (IsAlgClosed (IsLocalRing.ResidueField A))
    rw [Algebra.finrank_eq_one_iff_bijective_algebraMap]
    exact IsAlgClosed.algebraMap_bijective_of_isIntegral (k := A ⧸ IsLocalRing.maximalIdeal A)
  let : Unique ((IsLocalRing.maximalIdeal A).primesOver (integralClosure A L)) :=
    { default := ⟨_, hmem⟩
      uniq := fun q => Subtype.ext (by
        have hq : (q : Ideal (integralClosure A L)) ∈
            ({IsLocalRing.maximalIdeal (integralClosure A L)} : Set (Ideal (integralClosure A L))) :=
          hs ▸ q.2
        exact Set.mem_singleton_iff.mp hq) }
  let : Fintype ((IsLocalRing.maximalIdeal A).primesOver (integralClosure A L)) :=
    Fintype.ofFinite _
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (IsLocalRing.maximalIdeal A)
    (integralClosure A L)
  rw [Fintype.sum_unique] at hsum
  have hsum' : (IsLocalRing.maximalIdeal (integralClosure A L)).ramificationIdx A *
      (IsLocalRing.maximalIdeal (integralClosure A L)).inertiaDeg A =
      Module.finrank A (integralClosure A L) := hsum
  rw [hre, hf, mul_one, hrank] at hsum'
  exact hsum'

end Gen3

theorem isAdicComplete_of_pow {R : Type*} [CommRing R] (I : Ideal R) (e : ℕ) (he : 0 < e)
    [h : IsAdicComplete (I ^ e) R] : IsAdicComplete I R := by
  have hpow : ∀ k : ℕ, (I ^ e) ^ k = I ^ (e * k) := fun k => (pow_mul I e k).symm
  have hle : ∀ n : ℕ, (I ^ (e * n) • (⊤ : Submodule R R)) ≤ (I ^ n • (⊤ : Submodule R R)) := by
    intro n
    exact Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_mul_of_pos_left n he))
  refine { haus' := fun x hx => ?_, prec' := fun f hf => ?_ }
  · refine h.toIsHausdorff.haus x (fun k => ?_)
    rw [hpow]
    exact hx (e * k)
  · have hg : ∀ {m n : ℕ}, m ≤ n →
        f (e * m) ≡ f (e * n) [SMOD ((I ^ e) ^ m • (⊤ : Submodule R R))] := by
      intro m n hmn
      rw [hpow]
      exact hf (Nat.mul_le_mul_left e hmn)
    obtain ⟨Lm, hL⟩ := h.toIsPrecomplete.prec hg
    refine ⟨Lm, fun n => ?_⟩
    have h1 : f n ≡ f (e * n) [SMOD (I ^ n • (⊤ : Submodule R R))] :=
      hf (Nat.le_mul_of_pos_left n he)
    have h2 : f (e * n) ≡ Lm [SMOD (I ^ n • (⊤ : Submodule R R))] := by
      refine SModEq.mono ?_ (hL n)
      rw [hpow]
      exact hle n
    exact h1.trans h2

section Gen4
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  [IsAlgClosed (IsLocalRing.ResidueField A)]
  {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]
  {L : Type*} [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [FiniteDimensional K L] [CharZero K]

include K

omit [IsAlgClosed (IsLocalRing.ResidueField A)] in
theorem B_lies [IsLocalRing (integralClosure A L)] : (IsLocalRing.maximalIdeal (integralClosure A L)).LiesOver
    (IsLocalRing.maximalIdeal A) := by
  have hdvr := B_dvr (A := A) (K := K) (L := L)
  have hded : IsDedekindDomain (integralClosure A L) := integralClosure.isDedekindDomain A K L
  have hfin := B_finite (A := A) (K := K) (L := L)
  have hinj := A_B_inj (A := A) (K := K) (L := L)
  have hp0 : IsLocalRing.maximalIdeal A ≠ ⊥ := by
    intro h
    exact IsDiscreteValuationRing.not_isField A (IsLocalRing.isField_iff_maximalIdeal_eq.mpr h)
  have : FaithfulSMul A (integralClosure A L) :=
    (faithfulSMul_iff_algebraMap_injective A _).mpr hinj
  have hs := IsLocalRing.primesOver_eq (R := A) (A := integralClosure A L)
    (p := IsLocalRing.maximalIdeal A) hp0
  have hmem : IsLocalRing.maximalIdeal (integralClosure A L) ∈
      (IsLocalRing.maximalIdeal A).primesOver (integralClosure A L) := by
    rw [hs]; rfl
  exact hmem.2

theorem B_residue [IsLocalRing (integralClosure A L)] (x : integralClosure A L) : ∃ a : A,
    algebraMap A (integralClosure A L) a - x ∈ IsLocalRing.maximalIdeal (integralClosure A L) := by
  have hfin := B_finite (A := A) (K := K) (L := L)
  have := B_lies (A := A) (K := K) (L := L)
  let : Field (A ⧸ IsLocalRing.maximalIdeal A) := Ideal.Quotient.field _
  have : IsAlgClosed (A ⧸ IsLocalRing.maximalIdeal A) :=
    inferInstanceAs (IsAlgClosed (IsLocalRing.ResidueField A))
  have hb := IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := A ⧸ IsLocalRing.maximalIdeal A)
    (K := integralClosure A L ⧸ IsLocalRing.maximalIdeal (integralClosure A L))
  obtain ⟨c, hc⟩ := hb.2 (Ideal.Quotient.mk _ x)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  refine ⟨a, ?_⟩
  rw [← Ideal.Quotient.eq, ← hc]
  rfl

end Gen4

section Gen5
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  [IsAlgClosed (IsLocalRing.ResidueField A)]
  {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]
  {L : Type*} [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [FiniteDimensional K L] [CharZero K]

include K

theorem B_root (hchar : ∀ n : ℕ, n ≠ 0 → IsUnit (n : A)) (ϖ : A) (hϖ : Irreducible ϖ) :
    ∃ x : integralClosure A L,
      x ^ (Module.finrank K L) = algebraMap A (integralClosure A L) ϖ := by
  have hloc := B_local (A := A) (K := K) (L := L)
  have hdvr := B_dvr (A := A) (K := K) (L := L)
  have hcomp := B_complete (A := A) (K := K) (L := L)
  obtain ⟨π, u, hπ, hu⟩ := B_ramification (A := A) (K := K) (L := L) ϖ hϖ
  have hn : 0 < Module.finrank K L := Module.finrank_pos
  have hpsp : IsLocalRing.maximalIdeal A = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hmB : IsLocalRing.maximalIdeal (integralClosure A L) = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
  have hJ : (IsLocalRing.maximalIdeal A).map (algebraMap A (integralClosure A L)) =
      IsLocalRing.maximalIdeal (integralClosure A L) ^ (Module.finrank K L) := by
    rw [hpsp, Ideal.map_span, Set.image_singleton, hu, hmB,
      Ideal.span_singleton_mul_left_unit u.isUnit, Ideal.span_singleton_pow]
  rw [hJ] at hcomp
  have : IsAdicComplete (IsLocalRing.maximalIdeal (integralClosure A L))
      (integralClosure A L) := isAdicComplete_of_pow _ _ hn
  have : HenselianRing (integralClosure A L) (IsLocalRing.maximalIdeal (integralClosure A L)) :=
    IsAdicComplete.henselianRing _ _
  obtain ⟨a, ha⟩ := B_residue (A := A) (K := K) (L := L) (u : integralClosure A L)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (IsLocalRing.residue A a) hn
  obtain ⟨d, rfl⟩ := IsLocalRing.residue_surjective z
  have hd : d ^ (Module.finrank K L) - a ∈ IsLocalRing.maximalIdeal A := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow, hz, sub_self]
  set n := Module.finrank K L with hndef
  have hdB : algebraMap A (integralClosure A L) (d ^ n) - algebraMap A (integralClosure A L) a ∈ IsLocalRing.maximalIdeal (integralClosure A L) := by
    rw [← map_sub]
    have : algebraMap A (integralClosure A L) (d ^ n - a) ∈ (IsLocalRing.maximalIdeal A).map (algebraMap A (integralClosure A L)) :=
      Ideal.mem_map_of_mem _ hd
    exact B_J_le (A := A) (K := K) (L := L) this
  have hroot : (algebraMap A (integralClosure A L) d) ^ n - (u : (integralClosure A L)) ∈ IsLocalRing.maximalIdeal (integralClosure A L) := by
    have h1 : (algebraMap A (integralClosure A L) d) ^ n - (u : (integralClosure A L)) =
        (algebraMap A (integralClosure A L) (d ^ n) - algebraMap A (integralClosure A L) a) + (algebraMap A (integralClosure A L) a - (u : (integralClosure A L))) := by
      rw [map_pow]; ring
    rw [h1]
    exact Ideal.add_mem _ hdB ha
  have hun : IsUnit (algebraMap A (integralClosure A L) d) := by
    by_contra hcon
    have hm : algebraMap A (integralClosure A L) d ∈ IsLocalRing.maximalIdeal (integralClosure A L) := hcon
    have hm2 : (algebraMap A (integralClosure A L) d) ^ n ∈ IsLocalRing.maximalIdeal (integralClosure A L) :=
      Ideal.pow_mem_of_mem _ hm n hn
    have : (u : (integralClosure A L)) ∈ IsLocalRing.maximalIdeal (integralClosure A L) := by
      have h3 := Ideal.sub_mem _ hm2 hroot
      simp at h3
    exact (IsLocalRing.mem_maximalIdeal _).mp this u.isUnit
  have hmon : ((Polynomial.X : (integralClosure A L)[X]) ^ n - Polynomial.C (u : (integralClosure A L))).Monic :=
    Polynomial.monic_X_pow_sub_C _ hn.ne'
  have hder : IsUnit (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (integralClosure A L))
      (((Polynomial.X : (integralClosure A L)[X]) ^ n - Polynomial.C (u : (integralClosure A L))).derivative.eval (algebraMap A (integralClosure A L) d))) := by
    refine IsUnit.map _ ?_
    have : ((Polynomial.X : (integralClosure A L)[X]) ^ n - Polynomial.C (u : (integralClosure A L))).derivative.eval (algebraMap A (integralClosure A L) d) =
        (n : (integralClosure A L)) * (algebraMap A (integralClosure A L) d) ^ (n - 1) := by
      simp [Polynomial.derivative_X_pow]
    rw [this]
    refine IsUnit.mul ?_ (hun.pow _)
    have := (hchar n hn.ne').map (algebraMap A (integralClosure A L))
    simpa using this
  have hev : ((Polynomial.X : (integralClosure A L)[X]) ^ n - Polynomial.C (u : (integralClosure A L))).eval (algebraMap A (integralClosure A L) d) ∈
      IsLocalRing.maximalIdeal (integralClosure A L) := by
    simpa using hroot
  obtain ⟨w, hw, -⟩ := HenselianRing.is_henselian _ hmon (algebraMap A (integralClosure A L) d) hev hder
  refine ⟨π * w, ?_⟩
  have hw' : w ^ n = (u : (integralClosure A L)) := by
    have := hw.eq_zero
    simpa [sub_eq_zero] using this
  rw [mul_pow, hw', hu, mul_comm]

end Gen5

theorem tt_eq : tt = ((PowerSeries.X : PowerSeries ℂ) : ℂ⸨X⸩) := by
  rw [PowerSeries.coe_X]

theorem irr_aux (n : ℕ) (hn : n ≠ 0) :
    Irreducible ((Polynomial.X : ℂ⸨X⸩[X]) ^ n - Polynomial.C tt) := by
  have hmon : ((Polynomial.X : (PowerSeries ℂ)[X]) ^ n -
      Polynomial.C (PowerSeries.X : PowerSeries ℂ)).Monic :=
    Polynomial.monic_X_pow_sub_C _ hn
  have hprime : (Ideal.span {(PowerSeries.X : PowerSeries ℂ)}).IsPrime :=
    (Ideal.span_singleton_prime PowerSeries.X_ne_zero).mpr PowerSeries.X_prime
  have hdeg : ((Polynomial.X : (PowerSeries ℂ)[X]) ^ n -
      Polynomial.C (PowerSeries.X : PowerSeries ℂ)).degree = n :=
    Polynomial.degree_X_pow_sub_C (Nat.pos_of_ne_zero hn) _
  have hirr : Irreducible ((Polynomial.X : (PowerSeries ℂ)[X]) ^ n -
      Polynomial.C (PowerSeries.X : PowerSeries ℂ)) := by
    refine Polynomial.irreducible_of_eisenstein_criterion hprime ?_ ?_ ?_ ?_ hmon.isPrimitive
    · rw [hmon.leadingCoeff]
      exact hprime.ne_top ∘ (Ideal.eq_top_iff_one _).mpr
    · intro i hi
      rw [hdeg] at hi
      have hi' : i < n := by exact_mod_cast hi
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      by_cases h0 : i = 0
      · subst h0
        simp only [if_true, hn.symm, if_false, zero_sub]
        exact Ideal.neg_mem_iff _ |>.mpr (Ideal.subset_span rfl)
      · simp [h0, hi'.ne]
    · rw [hdeg]; exact_mod_cast Nat.pos_of_ne_zero hn
    · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      simp only [if_true, hn.symm, if_false, zero_sub]
      intro hmem
      rw [Ideal.neg_mem_iff, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
        PowerSeries.X_pow_dvd_iff] at hmem
      have := hmem 1 (by norm_num)
      simp at this
  have := (hmon.irreducible_iff_irreducible_map_fraction_map (K := ℂ⸨X⸩)).mp hirr
  have hmap : Polynomial.map (algebraMap (PowerSeries ℂ) ℂ⸨X⸩)
      ((Polynomial.X : (PowerSeries ℂ)[X]) ^ n - Polynomial.C (PowerSeries.X : PowerSeries ℂ)) =
      (Polynomial.X : ℂ⸨X⸩[X]) ^ n - Polynomial.C tt := by
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, tt_eq]
    rfl
  rw [hmap] at this
  exact this

theorem root_exists (L : Type) [Field L] [Algebra ℂ⸨X⸩ L] [FiniteDimensional ℂ⸨X⸩ L] :
    ∃ x : L, x ^ (Module.finrank ℂ⸨X⸩ L) = algebraMap ℂ⸨X⸩ L tt := by
  let : Algebra (PowerSeries ℂ) L :=
    ((algebraMap ℂ⸨X⸩ L).comp (algebraMap (PowerSeries ℂ) ℂ⸨X⸩)).toAlgebra
  have : IsScalarTower (PowerSeries ℂ) ℂ⸨X⸩ L := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  have : CharZero ℂ⸨X⸩ :=
    charZero_of_injective_algebraMap (R := ℂ) (algebraMap ℂ ℂ⸨X⸩).injective
  have : IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries ℂ)) (PowerSeries ℂ) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  have : IsAlgClosed (IsLocalRing.ResidueField (PowerSeries ℂ)) :=
    IsAlgClosed.of_ringEquiv ℂ _ (PowerSeries.residueFieldOfPowerSeries (k := ℂ)).symm
  have hchar : ∀ n : ℕ, n ≠ 0 → IsUnit (n : PowerSeries ℂ) := by
    intro n hn
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [hn]
  obtain ⟨x, hx⟩ := B_root (A := PowerSeries ℂ) (K := ℂ⸨X⸩) (L := L) hchar PowerSeries.X
    PowerSeries.X_irreducible
  refine ⟨(x : L), ?_⟩
  have h1 := congrArg (fun y : integralClosure (PowerSeries ℂ) L => (y : L)) hx
  simp only [Subalgebra.coe_pow] at h1
  rw [h1, tt_eq]
  rfl

theorem classify (L : Type) [Field L] [Algebra ℂ⸨X⸩ L] [FiniteDimensional ℂ⸨X⸩ L] :
    Nonempty (L ≃ₐ[ℂ⸨X⸩]
      AdjoinRoot ((Polynomial.X : ℂ⸨X⸩[X]) ^ (Module.finrank ℂ⸨X⸩ L) - Polynomial.C tt)) := by
  obtain ⟨x, hx⟩ := root_exists L
  have hn : Module.finrank ℂ⸨X⸩ L ≠ 0 := Module.finrank_pos.ne'
  have hirr := irr_aux (Module.finrank ℂ⸨X⸩ L) hn
  have : Fact (Irreducible ((Polynomial.X : ℂ⸨X⸩[X]) ^ (Module.finrank ℂ⸨X⸩ L) -
      Polynomial.C tt)) := ⟨hirr⟩
  let φ := AdjoinRoot.liftAlgHom ((Polynomial.X : ℂ⸨X⸩[X]) ^ (Module.finrank ℂ⸨X⸩ L) -
      Polynomial.C tt) (Algebra.ofId ℂ⸨X⸩ L) x (by
    simp [Polynomial.eval₂_sub, hx])
  let : Field (AdjoinRoot ((Polynomial.X : ℂ⸨X⸩[X]) ^ (Module.finrank ℂ⸨X⸩ L) -
      Polynomial.C tt)) := AdjoinRoot.instField
  have hinj : Function.Injective φ := by
    exact (φ.toRingHom).injective
  have hf0 : ((Polynomial.X : ℂ⸨X⸩[X]) ^ (Module.finrank ℂ⸨X⸩ L) - Polynomial.C tt) ≠ 0 :=
    hirr.ne_zero
  have hdeg : ((Polynomial.X : ℂ⸨X⸩[X]) ^ (Module.finrank ℂ⸨X⸩ L) -
      Polynomial.C tt).natDegree = Module.finrank ℂ⸨X⸩ L :=
    Polynomial.natDegree_X_pow_sub_C
  have : FiniteDimensional ℂ⸨X⸩ (AdjoinRoot ((Polynomial.X : ℂ⸨X⸩[X]) ^
      (Module.finrank ℂ⸨X⸩ L) - Polynomial.C tt)) := (AdjoinRoot.powerBasis hf0).finite
  have hrank : Module.finrank ℂ⸨X⸩ (AdjoinRoot ((Polynomial.X : ℂ⸨X⸩[X]) ^
      (Module.finrank ℂ⸨X⸩ L) - Polynomial.C tt)) = Module.finrank ℂ⸨X⸩ L := by
    rw [(AdjoinRoot.powerBasis hf0).finrank]
    exact hdeg
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank (f := φ.toLinearMap)).mp hinj
  exact ⟨(AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_334720.main := by
  exact ⟨irr_aux, fun L => classify L⟩
