import OMAReductions.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R1
import Mathlib
-- Credit: @lettucrisp

open CategoryTheory Opposite Limits AlgebraicGeometry TopologicalSpace

namespace OMA.CurveResolution

open scoped Classical

/-! ### Module 1: Krull dimension on affine opens of 1-dimensional integral schemes -/

lemma ringKrullDim_le_one_of_isAffineOpen
    {X : Scheme.{0}} (hX : topologicalKrullDim X = 1)
    {U : X.Opens} (hU : IsAffineOpen U) :
    ringKrullDim Γ(X, U) ≤ 1 := by
  calc ringKrullDim Γ(X, U)
      = topologicalKrullDim (PrimeSpectrum Γ(X, U)) :=
          (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(X, U)).symm
    _ = topologicalKrullDim (Spec Γ(X, U)) := rfl
    _ = topologicalKrullDim U :=
          hU.isoSpec.inv.homeomorph.isHomeomorph.topologicalKrullDim_eq
    _ ≤ topologicalKrullDim X :=
          U.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le
    _ = 1 := hX

lemma isField_of_isDomain_of_ringKrullDim_le_zero
    {R : Type*} [CommRing R] [IsDomain R] (h : ringKrullDim R ≤ 0) :
    IsField R := by
  have hle : Ring.KrullDimLE 0 R := Ring.krullDimLE_iff.mpr h
  have hbot : (⊥ : Ideal R).IsMaximal :=
    Ring.krullDimLE_zero_iff.mp hle ⊥ Ideal.isPrime_bot
  letI : Field (R ⧸ (⊥ : Ideal R)) := Ideal.Quotient.field (⊥ : Ideal R)
  exact (RingEquiv.quotientBot R).toMulEquiv.symm.isField (Field.toIsField (R ⧸ (⊥ : Ideal R)))

lemma isField_of_isDomain_of_isIntegral_field
    {k R : Type*} [Field k] [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra.IsIntegral k R] : IsField R := by
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => ?_⟩
  have hinj : Function.Injective (algebraMap k R) := RingHom.injective _
  have hint := Algebra.IsIntegral.isIntegral (R := k) a
  let p := minpoly k a
  have hp_irr : Irreducible p := minpoly.irreducible hint
  have hp_ne : p ≠ 0 := hp_irr.ne_zero
  have hc0 : p.coeff 0 ≠ 0 := by
    intro h0
    have hdvd : Polynomial.X ∣ p := Polynomial.X_dvd_iff.mpr h0
    obtain ⟨q, hq_eq⟩ := hdvd
    rcases hp_irr.isUnit_or_isUnit hq_eq with hX | hq
    · exact Polynomial.not_isUnit_X hX
    · have hX_zero : Polynomial.aeval a (Polynomial.X : Polynomial k) = 0 ∨ Polynomial.aeval a q = 0 := by
        have hma0 : Polynomial.aeval a p = 0 := minpoly.aeval k a
        rw [hq_eq, map_mul] at hma0
        exact mul_eq_zero.mp hma0
      rcases hX_zero with h1 | h2
      · simp at h1; exact ha h1
      · have hdeg : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hq
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.aeval_C] at h2
        have hq0 : q.coeff 0 = 0 := hinj (by simpa using h2)
        apply hp_ne
        rw [hq_eq, Polynomial.eq_C_of_natDegree_eq_zero hdeg, hq0, map_zero, mul_zero]
  have hsum : (p.divX).aeval a * a + algebraMap k R (p.coeff 0) = 0 := by
    have hsplit : p = Polynomial.X * p.divX + Polynomial.C (p.coeff 0) := by
      simpa [add_comm, mul_comm] using (Polynomial.X_mul_divX_add p).symm
    have hma : Polynomial.aeval a p = 0 := minpoly.aeval k a
    rw [hsplit, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hma
    simpa [mul_comm] using hma
  refine ⟨-(algebraMap k R (p.coeff 0)⁻¹ * (p.divX).aeval a), ?_⟩
  have h1 : a * (algebraMap k R (p.coeff 0)⁻¹ * (p.divX).aeval a) = -1 := by
    have hmul := congrArg (fun x => algebraMap k R (p.coeff 0)⁻¹ * x) hsum
    simp only [mul_add, mul_zero, ← map_mul, inv_mul_cancel₀ hc0, map_one] at hmul
    linear_combination hmul
  linear_combination -h1

lemma finiteType_sections_of_isAffineOpen
    {k : Type} [Field k] {X : Scheme.{0}} (sX : X ⟶ Spec (.of k))
    [LocallyOfFiniteType sX] {U : X.Opens} (hU : IsAffineOpen U) :
    letI : Algebra k Γ(X, U) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appLE ⊤ U (by simp)).hom.toAlgebra
    Algebra.FiniteType k Γ(X, U) := by
  let _ : Algebra k Γ(X, U) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appLE ⊤ U (by simp)).hom.toAlgebra
  have hft : (sX.appLE ⊤ U (by simp)).hom.FiniteType :=
    sX.finiteType_appLE (isAffineOpen_top (Spec (.of k))) hU (by simp)
  have hbi : (Scheme.ΓSpecIso (.of k)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm.surjective
  exact RingHom.finiteType_algebraMap.mp (hft.comp hbi)

lemma ringKrullDim_eq_one_of_isAffineOpen
    {k : Type} [Field k] {X : Scheme.{0}} (sX : X ⟶ Spec (.of k))
    [IsIntegral X] [LocallyOfFiniteType sX]
    (hX : topologicalKrullDim X = 1)
    {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] :
    ringKrullDim Γ(X, U) = 1 := by
  have hle : ringKrullDim Γ(X, U) ≤ 1 := ringKrullDim_le_one_of_isAffineOpen hX hU
  have hge : 0 ≤ ringKrullDim Γ(X, U) := ringKrullDim_nonneg_of_nontrivial
  by_contra hne
  have hle0 : ringKrullDim Γ(X, U) ≤ 0 := by
    cases hd : ringKrullDim Γ(X, U) with
    | bot => exact bot_le
    | coe n =>
      induction n using ENat.recTopCoe with
      | top =>
        rw [hd] at hle
        exact absurd hle (by decide)
      | coe m =>
        rw [hd] at hle hne
        have hm1 : m ≤ 1 := by exact_mod_cast WithBot.coe_le_coe.mp hle
        have hmne : m ≠ 1 := fun h => hne (by simp [h])
        have hm0 : m = 0 := by omega
        simp [hm0]
  have hfieldU : IsField Γ(X, U) := isField_of_isDomain_of_ringKrullDim_le_zero hle0
  letI : Algebra k Γ(X, U) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appLE ⊤ U (by simp)).hom.toAlgebra
  have hftU : Algebra.FiniteType k Γ(X, U) := finiteType_sections_of_isAffineOpen sX hU
  letI : Field Γ(X, U) := hfieldU.toField
  have hfinU : Module.Finite k Γ(X, U) := finite_of_finite_type_of_isJacobsonRing k Γ(X, U)
  have hintU : Algebra.IsIntegral k Γ(X, U) := inferInstance
  have hfracU : IsFractionRing Γ(X, U) X.functionField :=
    AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen X U hU
  have hsurj : Function.Surjective (X.germToFunctionField U) := by
    intro y
    obtain ⟨⟨a, ⟨b, hb⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors Γ(X, U)) y
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    refine ⟨a * b⁻¹, ?_⟩
    rw [IsLocalization.eq_mk'_iff_mul_eq]
    change X.germToFunctionField U (a * b⁻¹) * X.germToFunctionField U b =
      X.germToFunctionField U a
    rw [← map_mul, mul_assoc, inv_mul_cancel₀ hb0, mul_one]
  letI : Algebra k X.functionField :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appLE ⊤ U (by simp) ≫
      X.germToFunctionField U).hom.toAlgebra
  have hintK : Algebra.IsIntegral k X.functionField := by
    refine Algebra.isIntegral_def.mpr fun y => ?_
    obtain ⟨x, rfl⟩ := hsurj y
    exact (Algebra.IsIntegral.isIntegral (R := k) x).map
      ({ toRingHom := (X.germToFunctionField U).hom, commutes' := fun _ => rfl } : Γ(X, U) →ₐ[k] X.functionField)
  have hsubX : Subsingleton X := by
    refine ⟨fun x y => ?_⟩
    have hspec : ∀ z : X, z = genericPoint X := fun z => by
      obtain ⟨_, ⟨V, hV, rfl⟩, hzV, -⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
      haveI : Nonempty V := ⟨⟨z, hzV⟩⟩
      letI : Algebra k Γ(X, V) :=
        ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appLE ⊤ V (by simp)).hom.toAlgebra
      have hg_eq :
          ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appLE ⊤ V (by simp) ≫ X.germToFunctionField V).hom =
          ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appLE ⊤ U (by simp) ≫ X.germToFunctionField U).hom := by
        have hV' : (sX.appLE (⊤ : (Spec (.of k)).Opens) V (by simp) ≫ X.germToFunctionField V) =
            (sX.app ⊤ ≫ X.presheaf.germ (sX ⁻¹ᵁ ⊤) (genericPoint X) (by simp)) := by
          simp only [Scheme.Hom.appLE, Scheme.germToFunctionField, Category.assoc, TopCat.Presheaf.germ_res]
        have hU' : (sX.appLE (⊤ : (Spec (.of k)).Opens) U (by simp) ≫ X.germToFunctionField U) =
            (sX.app ⊤ ≫ X.presheaf.germ (sX ⁻¹ᵁ ⊤) (genericPoint X) (by simp)) := by
          simp only [Scheme.Hom.appLE, Scheme.germToFunctionField, Category.assoc, TopCat.Presheaf.germ_res]
        exact congrArg CommRingCat.Hom.hom (congrArg ((Scheme.ΓSpecIso (.of k)).inv ≫ ·) (hV'.trans hU'.symm))
      let φV : Γ(X, V) →ₐ[k] X.functionField :=
        { toRingHom := (X.germToFunctionField V).hom
          commutes' := fun c =>
            congrArg (fun f : CommRingCat.of k →+* X.functionField => f c) hg_eq }
      have hintV : Algebra.IsIntegral k Γ(X, V) := by
        refine Algebra.isIntegral_def.mpr fun r => ?_
        obtain ⟨p, hp_monic, hp_eval⟩ := Algebra.IsIntegral.isIntegral (R := k) (φV r)
        refine ⟨p, hp_monic, X.germToFunctionField_injective V ?_⟩
        rw [map_zero]
        change φV (Polynomial.aeval r p) = 0
        rw [← Polynomial.aeval_algHom_apply]
        exact hp_eval
      have hfieldV : IsField Γ(X, V) := isField_of_isDomain_of_isIntegral_field (k := k)
      haveI hsubSpec : Subsingleton (Spec Γ(X, V)) := by
        letI : Field Γ(X, V) := hfieldV.toField
        exact inferInstanceAs (Subsingleton (PrimeSpectrum Γ(X, V)))
      have hsubV : Subsingleton V := hV.isoSpec.hom.homeomorph.injective.subsingleton
      have hgV : genericPoint X ∈ V :=
        ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr ⟨z, trivial, hzV⟩
      exact congrArg Subtype.val (@Subsingleton.elim V hsubV ⟨z, hzV⟩ ⟨genericPoint X, hgV⟩)
    rw [hspec x, hspec y]
  have hle0X : topologicalKrullDim X ≤ 0 := by
    refine Order.krullDim_nonpos_iff_forall_isMax.mpr fun Z W hZW x hx => ?_
    obtain ⟨z, hz⟩ := Z.2.nonempty
    exact Subsingleton.elim z x ▸ hz
  rw [hX] at hle0X
  exact absurd hle0X (by decide)

/-! ### Module 2: Noether normalization in dim 1 & finiteness of integral closure -/

lemma ringKrullDim_eq_of_isIntegral_of_injective
    {R S : Type*} [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]
    [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim R = ringKrullDim S := by
  apply le_antisymm
  · refine iSup_le fun l => ?_
    suffices ∃ l' : LTSeries (PrimeSpectrum S), l'.length = l.length by
      obtain ⟨l', hl'⟩ := this
      calc (l.length : WithBot ℕ∞) = (l'.length : WithBot ℕ∞) := by simp [hl']
        _ ≤ ringKrullDim S :=
            le_iSup (fun s : LTSeries (PrimeSpectrum S) => (s.length : WithBot ℕ∞)) l'
    suffices ∀ (n : ℕ) (p : Fin (n + 1) → PrimeSpectrum R),
        StrictMono p →
        ∃ q : Fin (n + 1) → PrimeSpectrum S,
          StrictMono q ∧ ∀ i, (q i).asIdeal.comap (algebraMap R S) = (p i).asIdeal by
      obtain ⟨q, hq_mono, _⟩ := this l.length l.toFun l.strictMono
      exact ⟨⟨l.length, q, fun i => hq_mono Fin.castSucc_lt_succ⟩, rfl⟩
    intro n
    induction n with
    | zero =>
      intro p _
      have hker : RingHom.ker (algebraMap R S) ≤ (p 0).asIdeal := by
        rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le
      obtain ⟨Q, hQp, hQc⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (p 0).asIdeal hker
      exact ⟨fun _ => ⟨Q, hQp⟩,
        fun i j hij => absurd (@Subsingleton.elim (Fin 1) inferInstance i j) hij.ne,
        fun i => by have : i = 0 := @Subsingleton.elim (Fin 1) inferInstance i 0; subst this; exact hQc⟩
    | succ m ih =>
      intro p hp
      obtain ⟨q, hq_mono, hq_comap⟩ :=
        ih (fun i => p i.castSucc) (hp.comp Fin.strictMono_castSucc)
      have hle_p : (p (Fin.last m).castSucc).asIdeal ≤ (p (Fin.last (m + 1))).asIdeal :=
        (hp (Fin.castSucc_lt_last (Fin.last m))).le
      have hle_q : (q (Fin.last m)).asIdeal.comap (algebraMap R S) ≤
          (p (Fin.last (m + 1))).asIdeal := by
        rw [hq_comap]; exact hle_p
      obtain ⟨Q, hleQ, hQp, hQc⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral (p (Fin.last (m + 1))).asIdeal
          (q (Fin.last m)).asIdeal hle_q
      let q' : Fin (m + 2) → PrimeSpectrum S := Fin.snoc q ⟨Q, hQp⟩
      have hq'_lt : ∀ i : Fin (m + 1), q' i.castSucc < q' (Fin.last (m + 1)) := by
        intro i
        simp only [q', Fin.snoc_castSucc, Fin.snoc_last]
        have hlt_comap : (q i).asIdeal.comap (algebraMap R S) < Q.comap (algebraMap R S) := by
          rw [hq_comap, hQc]
          exact hp (Fin.castSucc_lt_last i)
        have hle_i : (q i).asIdeal ≤ Q := by
          refine le_trans ?_ hleQ
          by_cases he : i = Fin.last m
          · subst he; exact le_rfl
          · exact (hq_mono (lt_of_le_of_ne (Fin.le_last i) he)).le
        exact lt_of_le_of_ne hle_i fun heq => hlt_comap.ne (congrArg (fun x : PrimeSpectrum S => x.asIdeal.comap (algebraMap R S)) heq)
      refine ⟨q', ?_, ?_⟩
      · intro i j hij
        by_cases hj : j = Fin.last (m + 1)
        · subst hj
          have hi : i ≠ Fin.last (m + 1) := hij.ne
          obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last hi
          exact hq'_lt i'
        · obtain ⟨j', rfl⟩ := Fin.eq_castSucc_of_ne_last hj
          have hi : i ≠ Fin.last (m + 1) := (lt_trans hij (Fin.castSucc_lt_last j')).ne
          obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last hi
          simp only [q', Fin.snoc_castSucc]
          exact hq_mono (Fin.castSucc_lt_castSucc_iff.mp hij)
      · intro i
        by_cases hi : i = Fin.last (m + 1)
        · subst hi; simp [q', hQc]
        · obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last hi
          simp [q', hq_comap]
  · refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) ?_
    intro I J hIJ
    obtain ⟨hIJ_le, x, hxJ, hxI⟩ := SetLike.lt_iff_le_and_exists.mp (show I.asIdeal < J.asIdeal from hIJ)
    exact Ideal.comap_lt_comap_of_integral_mem_sdiff hIJ_le ⟨hxJ, hxI⟩
      (Algebra.IsIntegral.isIntegral (R := R) x)

lemma exists_finite_inj_polynomial_of_krullDim_eq_one
    {k A : Type*} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (hdim : ringKrullDim A = 1) :
    ∃ φ : Polynomial k →ₐ[k] A, Function.Injective φ ∧ φ.Finite := by
  obtain ⟨s, g, hginj, hgfin⟩ := exists_finite_inj_algHom_of_fg k A
  have hs : s = 1 := by
    letI : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
    haveI : Module.Finite (MvPolynomial (Fin s) k) A := hgfin
    haveI : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := Algebra.IsIntegral.of_finite _ _
    have hdeq : ringKrullDim (MvPolynomial (Fin s) k) = ringKrullDim A :=
      ringKrullDim_eq_of_isIntegral_of_injective hginj
    have hd_mv : ringKrullDim (MvPolynomial (Fin s) k) = (s : WithBot ℕ∞) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
      simp
    rw [hd_mv, hdim] at hdeq
    exact_mod_cast WithBot.coe_injective (by simpa using hdeq)
  let eIdx : Fin 1 ≃ Fin s := (finCongr hs).symm
  let e : Polynomial k ≃ₐ[k] MvPolynomial (Fin s) k :=
    (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.trans (MvPolynomial.renameEquiv k eIdx)
  refine ⟨g.comp e.toAlgHom, hginj.comp e.injective, ?_⟩
  have he_fin : e.toRingHom.Finite := RingHom.Finite.of_surjective e.toRingHom e.surjective
  exact RingHom.Finite.comp hgfin he_fin

lemma isFinite_iterateFrobenius_polynomial
    {k : Type*} [Field k] (q : ℕ) [ExpChar k q] [PerfectRing k q] (e : ℕ) :
    (iterateFrobenius (Polynomial k) q e).Finite := by
  haveI : ExpChar (Polynomial k) q := expChar_of_injective_algebraMap Polynomial.C_injective q
  let ψ : Polynomial k →+* Polynomial k := iterateFrobenius (Polynomial k) q e
  let S : Finset (Polynomial k) := (Finset.range (q ^ e)).image fun r => Polynomial.X ^ r
  have hmem_span : ∀ p : Polynomial k,
      p ∈ @Submodule.span (Polynomial k) (Polynomial k) _ _ ψ.toAlgebra.toModule (S : Set (Polynomial k)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      exact @Submodule.add_mem _ _ _ _ ψ.toAlgebra.toModule _ _ _ h₁ h₂
    | monomial i c =>
      have hqpos : 0 < q ^ e := pow_pos (expChar_pos k q) e
      let m := i / q ^ e
      let r := i % q ^ e
      have hdiv : i = q ^ e * m + r := (Nat.div_add_mod i (q ^ e)).symm
      have hr : r < q ^ e := Nat.mod_lt i hqpos
      obtain ⟨d, hd⟩ := (bijective_iterateFrobenius k q e).2 c
      have heq : Polynomial.monomial i c = ψ (Polynomial.monomial m d) * Polynomial.X ^ r := by
        change Polynomial.monomial i c = (Polynomial.monomial m d) ^ (q ^ e) * Polynomial.X ^ r
        have hd' : d ^ (q ^ e) = c := hd
        rw [Polynomial.monomial_pow, hd', mul_comm, Polynomial.X_pow_mul_monomial,
          mul_comm m (q ^ e), ← hdiv]
      have hmem : Polynomial.X ^ r ∈ (S : Set (Polynomial k)) :=
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, rfl⟩)
      let P := @Submodule.span (Polynomial k) (Polynomial k) _ _ ψ.toAlgebra.toModule
        (S : Set (Polynomial k))
      have hspan : Polynomial.X ^ r ∈ P :=
        @Submodule.subset_span (Polynomial k) (Polynomial k) _ _ ψ.toAlgebra.toModule _ _ hmem
      have hsmul : ψ (Polynomial.monomial m d) * Polynomial.X ^ r ∈ P :=
        P.smul_mem (Polynomial.monomial m d) hspan
      rw [heq]
      exact hsmul
  letI : Module (Polynomial k) (Polynomial k) := ψ.toAlgebra.toModule
  exact { fg_top := ⟨S, by rw [eq_top_iff]; intro p _; exact hmem_span p⟩ }

private lemma finite_fractionField_of_finite_inj
    {R A F K : Type*} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A]
    [Algebra R A] [Module.Finite R A] [Algebra.IsIntegral R A]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Algebra R K] [Algebra F K] [IsScalarTower R A K] [IsScalarTower R F K] :
    Module.Finite F K := by
  obtain ⟨sA, hsA⟩ := Module.Finite.fg_top (R := R) (M := A)
  let S : Finset K := sA.image (algebraMap A K)
  refine ⟨⟨S, ?_⟩⟩
  rw [eq_top_iff]
  have hA_in : ∀ a : A, algebraMap A K a ∈ Submodule.span F (S : Set K) := by
    intro a
    have ha : a ∈ Submodule.span R (sA : Set A) := hsA.symm ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · intro x hx
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
    · rw [map_zero]; exact (Submodule.span F (S : Set K)).zero_mem
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro r x _ hx
      rw [Algebra.smul_def, map_mul]
      have : algebraMap A K (algebraMap R A r) = algebraMap F K (algebraMap R F r) := by
        rw [← IsScalarTower.algebraMap_apply R A K, IsScalarTower.algebraMap_apply R F K]
      rw [this, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hx
  intro y _
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hy⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) y
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbK0 : algebraMap A K b ≠ 0 :=
    fun h => hb0 (IsFractionRing.injective A K (h.trans (map_zero _).symm))
  have hint_b : IsIntegral F (algebraMap A K b) :=
    ((Algebra.IsIntegral.isIntegral (R := R) b).map (IsScalarTower.toAlgHom R A K)).tower_top
  let p := minpoly F (algebraMap A K b)
  have hp_irr : Irreducible p := minpoly.irreducible hint_b
  have hc0 : p.coeff 0 ≠ 0 := by
    intro h0
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0
    have hma : Polynomial.aeval (algebraMap A K b) p = 0 := minpoly.aeval F (algebraMap A K b)
    rw [hq, map_mul, Polynomial.aeval_X] at hma
    rcases mul_eq_zero.mp hma with h1 | h2
    · exact hbK0 h1
    · have hq0 : q ≠ 0 := fun h => hp_irr.ne_zero (by rw [hq, h, mul_zero])
      have hlt : q.natDegree < p.natDegree := by
        rw [hq, Polynomial.natDegree_X_mul hq0]; omega
      have hlt' : (q * Polynomial.C q.leadingCoeff⁻¹).natDegree < p.natDegree := by
        rw [Polynomial.natDegree_mul_C (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq0))]
        exact hlt
      have hq'0 : q * Polynomial.C q.leadingCoeff⁻¹ ≠ 0 :=
        mul_ne_zero hq0 (Polynomial.C_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq0)))
      have hlt_deg : (q * Polynomial.C q.leadingCoeff⁻¹).degree < p.degree := by
        rw [Polynomial.degree_eq_natDegree hq'0, Polynomial.degree_eq_natDegree hp_irr.ne_zero]
        exact WithBot.coe_lt_coe.mpr hlt'
      exact absurd (minpoly.min F (algebraMap A K b)
        (Polynomial.monic_mul_leadingCoeff_inv hq0) (by simp [map_mul, h2])) (not_le_of_gt hlt_deg)
  have hsplit : p = Polynomial.X * p.divX + Polynomial.C (p.coeff 0) := by
    simpa [add_comm, mul_comm] using (Polynomial.X_mul_divX_add p).symm
  have hsum : (p.divX).aeval (algebraMap A K b) * algebraMap A K b +
      algebraMap F K (p.coeff 0) = 0 := by
    have hma : Polynomial.aeval (algebraMap A K b) p = 0 := minpoly.aeval F (algebraMap A K b)
    rw [hsplit, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hma
    simpa [mul_comm] using hma
  have hinv_eq : (algebraMap A K b)⁻¹ =
      -((p.coeff 0)⁻¹ • (p.divX).aeval (algebraMap A K b)) := by
    apply inv_eq_of_mul_eq_one_right
    rw [mul_neg, Algebra.smul_def]
    have hmul := congrArg (fun x => algebraMap F K (p.coeff 0)⁻¹ * x) hsum
    simp only [mul_add, mul_zero, ← map_mul, inv_mul_cancel₀ hc0, map_one] at hmul
    exact neg_eq_iff_add_eq_zero.mpr (by simpa [mul_assoc, mul_comm, mul_left_comm] using hmul)
  have hmk_eq : IsLocalization.mk' K a ⟨b, hb⟩ =
      -(p.coeff 0)⁻¹ • ∑ i ∈ Finset.range (p.divX.natDegree + 1),
        p.divX.coeff i • algebraMap A K (a * b ^ i) := by
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    have hinv1 : IsLocalization.mk' K 1 ⟨b, hb⟩ = (algebraMap A K b)⁻¹ :=
      (IsLocalization.eq_mk'_iff_mul_eq.mpr (by rw [inv_mul_cancel₀ hbK0, map_one])).symm
    rw [hinv1, hinv_eq, Polynomial.aeval_eq_sum_range, mul_neg, mul_smul_comm, ← neg_smul,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, ← map_pow, ← map_mul]
  dsimp only at hy
  rw [← hy, hmk_eq]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => ?_)
  exact Submodule.smul_mem _ _ (hA_in (a * b ^ i))

private structure PullbackMod {R : Type*} [CommRing R] (ψ : R →+* R) (B : Type*) where
  val : B

private lemma PullbackMod.ext {R : Type*} [CommRing R] {ψ : R →+* R} {B : Type*}
    {x y : PullbackMod ψ B} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

private lemma module_finite_of_ringHom_finite_inj
    {R A B : Type*} [CommRing R] [IsNoetherianRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Module.Finite R B]
    (ψ : R →+* R) (hψ_fin : ψ.Finite)
    (f : A →+* B) (hf_inj : Function.Injective f)
    (hf_comm : ∀ r : R, f (algebraMap R A r) = algebraMap R B (ψ r)) :
    Module.Finite R A := by
  letI : AddCommGroup (PullbackMod ψ B) :=
    { add := fun x y => ⟨x.val + y.val⟩
      zero := ⟨0⟩
      neg := fun x => ⟨-x.val⟩
      add_assoc := fun x y z => PullbackMod.ext (add_assoc x.val y.val z.val)
      zero_add := fun x => PullbackMod.ext (zero_add x.val)
      add_zero := fun x => PullbackMod.ext (add_zero x.val)
      nsmul := fun n x => ⟨n • x.val⟩
      nsmul_zero := fun x => PullbackMod.ext (zero_nsmul x.val)
      nsmul_succ := fun n x => PullbackMod.ext (succ_nsmul x.val n)
      zsmul := fun n x => ⟨n • x.val⟩
      zsmul_zero' := fun x => PullbackMod.ext (zero_zsmul x.val)
      zsmul_succ' := fun n x => PullbackMod.ext (SubNegMonoid.zsmul_succ' n x.val)
      zsmul_neg' := fun n x => PullbackMod.ext (SubNegMonoid.zsmul_neg' n x.val)
      neg_add_cancel := fun x => PullbackMod.ext (neg_add_cancel x.val)
      add_comm := fun x y => PullbackMod.ext (add_comm x.val y.val) }
  letI : Module R (PullbackMod ψ B) :=
    { smul := fun r x => ⟨(ψ r) • x.val⟩
      one_smul := fun x => PullbackMod.ext (by change ψ 1 • x.val = x.val; simp)
      mul_smul := fun r s x => PullbackMod.ext (by
        change ψ (r * s) • x.val = ψ r • (ψ s • x.val); rw [map_mul, mul_smul])
      smul_zero := fun r => PullbackMod.ext (smul_zero (ψ r))
      smul_add := fun r x y => PullbackMod.ext (smul_add (ψ r) x.val y.val)
      add_smul := fun r s x => PullbackMod.ext (by
        change ψ (r + s) • x.val = ψ r • x.val + ψ s • x.val; rw [map_add, add_smul])
      zero_smul := fun x => PullbackMod.ext (by
        change ψ 0 • x.val = 0; simp) }
  haveI : Module.Finite R (PullbackMod ψ B) := by
    letI : Module R R := ψ.toAlgebra.toModule
    obtain ⟨sR, hsR⟩ := hψ_fin.1
    obtain ⟨sB, hsB⟩ := Module.Finite.fg_top (R := R) (M := B)
    let S : Finset (PullbackMod ψ B) :=
      sR.biUnion fun t => sB.image fun b => (⟨t • b⟩ : PullbackMod ψ B)
    let P : Submodule R (PullbackMod ψ B) := Submodule.span R (S : Set (PullbackMod ψ B))
    have hbase : ∀ (y : B), y ∈ sB → ∀ a : R, (⟨a • y⟩ : PullbackMod ψ B) ∈ P := by
      intro y hy a
      let PR : Submodule R R := @Submodule.span R R _ _ ψ.toAlgebra.toModule (sR : Set R)
      have ha : a ∈ PR := by
        change a ∈ @Submodule.span R R _ _ ψ.toAlgebra.toModule (sR : Set R)
        rw [hsR]; exact Submodule.mem_top
      refine @Submodule.span_induction R R _ _ ψ.toAlgebra.toModule (sR : Set R)
        (p := fun u _ => (⟨u • y⟩ : PullbackMod ψ B) ∈ P) ?_ ?_ ?_ ?_ a ha
      · intro t ht
        exact Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image_of_mem _ hy⟩))
      · have h0 : (⟨(0 : R) • y⟩ : PullbackMod ψ B) = 0 := PullbackMod.ext (zero_smul R y)
        rw [h0]; exact P.zero_mem
      · intro u v _ _ hu hv
        have ha' : (⟨(u + v) • y⟩ : PullbackMod ψ B) = ⟨u • y⟩ + ⟨v • y⟩ :=
          PullbackMod.ext (add_smul u v y)
        rw [ha']; exact P.add_mem hu hv
      · intro r u _ hu
        change (⟨(ψ r * u) • y⟩ : PullbackMod ψ B) ∈ P
        rw [show (⟨(ψ r * u) • y⟩ : PullbackMod ψ B) = r • (⟨u • y⟩ : PullbackMod ψ B) from
          PullbackMod.ext (mul_smul (ψ r) u y)]
        exact P.smul_mem r hu
    refine ⟨⟨S, ?_⟩⟩
    rw [eq_top_iff]
    intro ⟨b⟩ _
    have hb : b ∈ Submodule.span R (sB : Set B) := hsB.symm ▸ Submodule.mem_top
    have hall : ∀ a : R, (⟨a • b⟩ : PullbackMod ψ B) ∈ P := by
      refine Submodule.span_induction
        (p := fun y _ => ∀ a : R, (⟨a • y⟩ : PullbackMod ψ B) ∈ P) ?_ ?_ ?_ ?_ hb
      · intro y hy a; exact hbase y hy a
      · intro a
        have h0 : (⟨a • (0 : B)⟩ : PullbackMod ψ B) = 0 := PullbackMod.ext (smul_zero a)
        rw [h0]; exact P.zero_mem
      · intro y z _ _ hy hz a
        have ha' : (⟨a • (y + z)⟩ : PullbackMod ψ B) = ⟨a • y⟩ + ⟨a • z⟩ :=
          PullbackMod.ext (smul_add a y z)
        rw [ha']; exact P.add_mem (hy a) (hz a)
      · intro c y _ hy a
        have hm' : (⟨a • (c • y)⟩ : PullbackMod ψ B) = ⟨(a * c) • y⟩ :=
          PullbackMod.ext (mul_smul a c y).symm
        rw [hm']; exact hy (a * c)
    have h1 := hall 1
    simpa [one_smul] using h1
  haveI : IsNoetherian R (PullbackMod ψ B) :=
    isNoetherian_of_isNoetherianRing_of_finite R (PullbackMod ψ B)
  let fLin : A →ₗ[R] PullbackMod ψ B :=
    { toFun := fun a => ⟨f a⟩
      map_add' := fun x y => by simp [map_add]; rfl
      map_smul' := fun r a => PullbackMod.ext (by
        change f (r • a) = ψ r • f a
        rw [Algebra.smul_def, map_mul, hf_comm, ← Algebra.smul_def]) }
  haveI : IsNoetherian R A :=
    isNoetherian_of_ker_bot fLin (LinearMap.ker_eq_bot_of_injective fun x y h =>
      hf_inj (congrArg PullbackMod.val h))
  exact Module.IsNoetherian.finite R A

private lemma finite_integralClosure_polynomial_posChar
    {k : Type*} [Field k] [PerfectField k] {q : ℕ} [Fact q.Prime] [CharP k q]
    {K : Type*} [Field K] [Algebra (Polynomial k) K]
    [Algebra (FractionRing (Polynomial k)) K]
    [IsScalarTower (Polynomial k) (FractionRing (Polynomial k)) K]
    [Module.Finite (FractionRing (Polynomial k)) K]
    (hRK_inj : Function.Injective (algebraMap (Polynomial k) K)) :
    Module.Finite (Polynomial k) (integralClosure (Polynomial k) K) := by
  let R := Polynomial k
  let F := FractionRing R
  have hqp : q.Prime := Fact.out
  haveI : CharP R q := charP_of_injective_algebraMap Polynomial.C_injective q
  haveI : CharP F q := charP_of_injective_algebraMap (IsFractionRing.injective R F) q
  haveI : CharP K q := charP_of_injective_algebraMap (RingHom.injective (algebraMap F K)) q
  haveI : ExpChar k q := ExpChar.prime hqp
  haveI : ExpChar R q := ExpChar.prime hqp
  haveI : ExpChar F q := ExpChar.prime hqp
  haveI : ExpChar K q := ExpChar.prime hqp
  let M : IntermediateField F K := separableClosure F K
  haveI : Algebra.IsSeparable F M := separableClosure.isSeparable F K
  haveI : Module.Finite F M := Submodule.finiteDimensional_of_le (le_top : M.toSubmodule ≤ ⊤)
  haveI : IsPurelyInseparable M K := separableClosure.isPurelyInseparable F K
  let bK := Module.finBasis F K
  have hpow : ∀ i, ∃ n : ℕ, (bK i) ^ (q ^ n) ∈ M := fun i => by
    obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem (F := M) (E := K) q (bK i)
    exact ⟨n, hy ▸ y.2⟩
  choose n hn using hpow
  let e : ℕ := Finset.univ.sup n
  have hmap_M : ∀ x : K, x ^ (q ^ e) ∈ M := by
    intro x
    have hx : x = ∑ i, bK.repr x i • bK i := (bK.sum_repr x).symm
    rw [hx]
    have hfrob : (∑ i, bK.repr x i • bK i) ^ (q ^ e) =
        ∑ i, (algebraMap F K (bK.repr x i)) ^ (q ^ e) * (bK i) ^ (q ^ e) := by
      change iterateFrobenius K q e (∑ i, bK.repr x i • bK i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_mul]; rfl
    rw [hfrob]
    refine M.sum_mem fun i _ => M.mul_mem ?_ ?_
    · rw [← map_pow]; exact M.algebraMap_mem _
    · have hle : n i ≤ e := Finset.le_sup (Finset.mem_univ i)
      have heq : q ^ e = q ^ n i * q ^ (e - n i) := by rw [← pow_add, Nat.add_sub_of_le hle]
      rw [heq, pow_mul]
      exact pow_mem (hn i) (q ^ (e - n i))
  have hfinM : Module.Finite R (integralClosure R M) := by
    haveI : IsNoetherian R (integralClosure R M) :=
      IsIntegralClosure.isNoetherian R F M (integralClosure R M)
    exact Module.IsNoetherian.finite R (integralClosure R M)
  let ψR : R →+* R := iterateFrobenius R q e
  have hψR_inj : Function.Injective ψR := iterateFrobenius_inj R q e
  have hψR_fin : ψR.Finite := isFinite_iterateFrobenius_polynomial q e
  let fK : integralClosure R K →+* integralClosure R M :=
    { toFun := fun x =>
        ⟨⟨(x : K) ^ (q ^ e), hmap_M x⟩, by
          obtain ⟨p, hp_monic, hp_eval⟩ := x.2
          refine ⟨p.map ψR, hp_monic.map ψR, ?_⟩
          apply Subtype.ext
          have hev : (Polynomial.eval₂ (algebraMap R M) (⟨(x : K) ^ (q ^ e), hmap_M x⟩ : M) (p.map ψR)).1 =
              Polynomial.eval₂ (algebraMap R K) ((x : K) ^ (q ^ e)) (p.map ψR) :=
            Polynomial.hom_eval₂ (p.map ψR) (algebraMap R M) M.val.toRingHom ⟨(x : K) ^ (q ^ e), hmap_M x⟩
          change (Polynomial.eval₂ (algebraMap R M) (⟨(x : K) ^ (q ^ e), hmap_M x⟩ : M) (p.map ψR)).1 = 0
          rw [hev, Polynomial.eval₂_map]
          have hcomp : (algebraMap R K).comp ψR =
              (iterateFrobenius K q e).comp (algebraMap R K) :=
            RingHom.ext fun r => by simp [ψR, iterateFrobenius_def, map_pow]
          rw [hcomp]
          change Polynomial.eval₂ ((iterateFrobenius K q e).comp (algebraMap R K))
            (iterateFrobenius K q e x) p = 0
          rw [← Polynomial.hom_eval₂]
          simp [hp_eval]⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp [mul_pow]
      map_zero' := by ext; simp [zero_pow (pow_ne_zero e hqp.ne_zero)]
      map_add' := fun x y => by ext; exact map_add (iterateFrobenius K q e) (x : K) (y : K) }
  have hfK_inj : Function.Injective fK := by
    intro x y hxy
    apply Subtype.ext
    have h : iterateFrobenius K q e (x : K) = iterateFrobenius K q e (y : K) :=
      congrArg (fun z : integralClosure R M => (z : K)) hxy
    exact iterateFrobenius_inj K q e h
  exact module_finite_of_ringHom_finite_inj ψR hψR_fin fK hfK_inj fun r => by
    apply Subtype.ext; apply Subtype.ext
    change (algebraMap R K r) ^ (q ^ e) = algebraMap R K (ψR r)
    rw [← map_pow]; rfl

private lemma finite_integralClosure_polynomial_charZero
    {k : Type*} [Field k] [CharP k 0]
    {K : Type*} [Field K] [Algebra (Polynomial k) K]
    [Algebra (FractionRing (Polynomial k)) K]
    [IsScalarTower (Polynomial k) (FractionRing (Polynomial k)) K]
    [Module.Finite (FractionRing (Polynomial k)) K] :
    Module.Finite (Polynomial k) (integralClosure (Polynomial k) K) := by
  let R := Polynomial k
  let F := FractionRing R
  haveI : CharZero k := CharP.charP_to_charZero k
  haveI : CharZero R := charZero_of_injective_algebraMap Polynomial.C_injective
  haveI : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective R F)
  haveI : CharZero K := charZero_of_injective_algebraMap (RingHom.injective (algebraMap F K))
  haveI : Algebra.IsSeparable F K := inferInstance
  haveI : IsNoetherian R (integralClosure R K) :=
    IsIntegralClosure.isNoetherian R F K (integralClosure R K)
  exact Module.IsNoetherian.finite R (integralClosure R K)

private lemma finite_integralClosure_of_tower
    {R A K : Type*} [CommRing R] [CommRing A] [CommRing K]
    [Algebra R A] [Algebra A K] [Algebra R K] [IsScalarTower R A K]
    [Algebra.IsIntegral R A] (h : Module.Finite R (integralClosure R K)) :
    Module.Finite A (integralClosure A K) := by
  have heq_ic : ∀ x : K, IsIntegral A x ↔ IsIntegral R x := fun x =>
    ⟨fun hx => isIntegral_trans (R := R) (A := A) x hx, fun hx => hx.tower_top⟩
  let toA : integralClosure R K →+ integralClosure A K :=
    { toFun := fun z => ⟨z.1, (heq_ic z.1).mpr z.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨s, hs⟩ := h.fg_top
  let s' : Finset (integralClosure A K) := s.image toA
  let PA : Submodule A (integralClosure A K) := Submodule.span A (s' : Set _)
  refine ⟨⟨s', ?_⟩⟩
  rw [eq_top_iff]
  intro y _
  have hy : (⟨y.1, (heq_ic y.1).mp y.2⟩ : integralClosure R K) ∈ Submodule.span R (s : Set _) := by
    rw [hs]; exact Submodule.mem_top
  have hmem : ∀ z ∈ Submodule.span R (s : Set _), toA z ∈ PA := fun z hz =>
    Submodule.span_induction (p := fun w _ => toA w ∈ PA)
      (fun w hw => Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hw)))
      PA.zero_mem
      (fun w₁ w₂ _ _ h₁ h₂ => by rw [map_add]; exact PA.add_mem h₁ h₂)
      (fun r w _ hw => by
        have hsm : toA (r • w) = algebraMap R A r • toA w :=
          Subtype.ext (by
            simp only [toA, AddMonoidHom.coe_mk, ZeroHom.coe_mk, SetLike.val_smul,
              Algebra.smul_def]
            rw [Subalgebra.coe_mul, Subalgebra.coe_mul]
            exact congrArg (· * w.1) (IsScalarTower.algebraMap_apply R A K r))
        rw [hsm]; exact PA.smul_mem (algebraMap R A r) hw)
      hz
  exact hmem ⟨y.1, (heq_ic y.1).mp y.2⟩ hy

lemma finite_integralClosure_of_perfectField_dim_one
    {k A : Type*} [Field k] [PerfectField k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (hdim : ringKrullDim A = 1)
    {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K] :
    Module.Finite A (integralClosure A K) := by
  obtain ⟨φ, hφ_inj, hφ_fin⟩ := exists_finite_inj_polynomial_of_krullDim_eq_one (k := k) hdim
  algebraize [φ.toRingHom]
  haveI : Module.Finite (Polynomial k) A := hφ_fin
  haveI : Algebra.IsIntegral (Polynomial k) A := Algebra.IsIntegral.of_finite _ _
  let R := Polynomial k
  let F := FractionRing R
  have hmap_ne : ∀ r : nonZeroDivisors R, IsUnit (((algebraMap A K).comp φ.toRingHom) r.1) := by
    intro ⟨r, hr⟩
    have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
    have hφ0 : φ r ≠ 0 := fun h => hr0 (hφ_inj (h.trans (map_zero φ).symm))
    exact isUnit_iff_ne_zero.mpr (by
      rw [RingHom.comp_apply]
      exact fun h => hφ0 (IsFractionRing.injective A K (h.trans (map_zero _).symm)))
  let ιFK : F →+* K := IsLocalization.lift (M := nonZeroDivisors R) (g := (algebraMap A K).comp φ.toRingHom) hmap_ne
  letI : Algebra R K := ((algebraMap A K).comp φ.toRingHom).toAlgebra
  algebraize [ιFK]
  haveI : IsScalarTower R A K := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower R F K := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap A K (φ r) = ιFK (algebraMap R F r)
    exact (IsLocalization.lift_eq hmap_ne r).symm
  haveI hfinFK : Module.Finite F K :=
    finite_fractionField_of_finite_inj (R := R) (A := A) (F := F) (K := K)
  have hRK_inj : Function.Injective (algebraMap R K) :=
    (IsFractionRing.injective A K).comp hφ_inj
  have hfin_intR : Module.Finite R (integralClosure R K) := by
    obtain ⟨q, hqk⟩ := CharP.exists k
    rcases CharP.char_is_prime_or_zero k q with hqp | hq0
    · haveI : Fact q.Prime := ⟨hqp⟩
      haveI : CharP k q := hqk
      exact finite_integralClosure_polynomial_posChar (k := k) (q := q) (K := K) hRK_inj
    · subst hq0
      haveI : CharP k 0 := hqk
      exact finite_integralClosure_polynomial_charZero (k := k) (K := K)
  exact finite_integralClosure_of_tower (R := R) (A := A) (K := K) hfin_intR

lemma isDedekindDomain_integralClosure_dim_one
    {k A K : Type*} [Field k] [PerfectField k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (hdim : ringKrullDim A = 1)
    [Field K] [Algebra A K] [IsFractionRing A K] :
    IsDedekindDomain (integralClosure A K) := by
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  haveI : Module.Finite A (integralClosure A K) :=
    finite_integralClosure_of_perfectField_dim_one (k := k) hdim
  haveI : Algebra.IsIntegral A (integralClosure A K) := Algebra.IsIntegral.of_finite _ _
  haveI : IsNoetherianRing (integralClosure A K) :=
    isNoetherianRing_iff.mpr (isNoetherian_of_tower A
      (isNoetherian_of_isNoetherianRing_of_finite A (integralClosure A K)))
  haveI : IsFractionRing (integralClosure A K) K :=
    { map_units := fun ⟨x, hx⟩ => isUnit_iff_ne_zero.mpr (fun h =>
        nonZeroDivisors.ne_zero hx (Subtype.ext h))
      surj := fun y => by
        obtain ⟨⟨a, ⟨b, hb⟩⟩, hy⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) y
        refine ⟨⟨⟨algebraMap A K a, isIntegral_algebraMap⟩,
          ⟨⟨algebraMap A K b, isIntegral_algebraMap⟩,
            mem_nonZeroDivisors_of_ne_zero (fun h => nonZeroDivisors.ne_zero hb
              (IsFractionRing.injective A K ((congrArg Subtype.val h).trans (map_zero _).symm)))⟩⟩, ?_⟩
        change y * algebraMap A K b = algebraMap A K a
        rw [← hy, IsLocalization.mk'_spec]
      exists_of_eq := fun {x y} h => ⟨1, by simpa using Subtype.ext h⟩ }
  haveI : IsIntegrallyClosed (integralClosure A K) :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn K).mpr <| isIntegrallyClosedIn_iff.mpr
      ⟨fun a b h => Subtype.ext h, fun {x} hx =>
        ⟨⟨x, isIntegral_trans (R := A) (A := integralClosure A K) x hx⟩, rfl⟩⟩
  have hdim' : ringKrullDim (integralClosure A K) = 1 := by
    rw [← ringKrullDim_eq_of_isIntegral_of_injective (R := A) (S := integralClosure A K)
      (fun a b h => IsFractionRing.injective A K (congrArg Subtype.val h))]
    exact hdim
  haveI : Ring.DimensionLEOne (integralClosure A K) :=
    ⟨fun {p} hp0 hpp =>
      (Ring.krullDimLE_one_iff_of_noZeroDivisors.mp (Ring.krullDimLE_iff.mpr hdim'.le)) p hp0 hpp⟩
  exact {}

/-! ### Module 3: Smoothness of 1-dim Dedekind domains of finite type over a perfect field -/

lemma smooth_of_isDedekindDomain_finiteType
    {k A' : Type*} [Field k] [PerfectField k] [CommRing A'] [IsDedekindDomain A'] [Algebra k A'] [Algebra.FiniteType k A'] :
    Algebra.Smooth k A' := by
  haveI : IsNoetherianRing A' := inferInstance
  haveI : Algebra.FinitePresentation k A' := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  refine ⟨Algebra.smoothLocus_eq_univ_iff.mp (Set.eq_univ_iff_forall.mpr fun p => ?_), inferInstance⟩
  change Algebra.FormallySmooth k (Localization.AtPrime p.asIdeal)
  let S := Localization.AtPrime p.asIdeal
  by_cases hp : p.asIdeal = ⊥
  · -- Generic point: `S` is a field, essentially of finite type over perfect `k`.
    let K₀ := FractionRing A'
    haveI : IsFractionRing A' S := by
      have heq : p.asIdeal.primeCompl = nonZeroDivisors A' := by
        ext x; simp [Ideal.primeCompl, hp, mem_nonZeroDivisors_iff_ne_zero]
      change IsLocalization (nonZeroDivisors A') S
      rw [← heq]; infer_instance
    let eA : S ≃ₐ[A'] K₀ := IsLocalization.algEquiv (nonZeroDivisors A') S K₀
    haveI : Algebra.EssFiniteType k K₀ := by
      refine RingHom.essFiniteType_algebraMap.mp ?_
      rw [IsScalarTower.algebraMap_eq k A' K₀]
      exact (RingHom.FiniteType.essFiniteType
          (RingHom.finiteType_algebraMap (A := k) (B := A').mpr inferInstance)).comp
        (RingHom.essFiniteType_algebraMap (R := A') (S := K₀).mpr
          (Algebra.EssFiniteType.of_isLocalization K₀ (nonZeroDivisors A')))
    have hfsK₀ : (algebraMap k K₀).FormallySmooth :=
      RingHom.formallySmooth_algebraMap.mpr (Algebra.FormallySmooth.of_perfectField (K := k) (L := K₀))
    have hcomp_eq : eA.symm.toRingEquiv.toRingHom.comp (algebraMap k K₀) =
        algebraMap k (Localization.AtPrime p.asIdeal) := by
      ext c
      change eA.symm (algebraMap k K₀ c) = algebraMap k S c
      rw [IsScalarTower.algebraMap_apply k A' K₀, IsScalarTower.algebraMap_apply k A' S]
      exact eA.symm.commutes (algebraMap k A' c)
    refine RingHom.formallySmooth_algebraMap.mp ?_
    rw [← hcomp_eq]
    exact hfsK₀.comp (RingHom.FormallySmooth.of_bijective eA.symm.bijective)
  · -- Closed point: `S` is a DVR with uniformizer `π`.
    haveI : IsDiscreteValuationRing S :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A' hp S
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible S
    have hπ0 : π ≠ 0 := hπ.ne_zero
    have hπ_mem : π ∈ IsLocalRing.maximalIdeal S :=
      (IsLocalRing.mem_maximalIdeal π).mpr (mem_nonunits_iff.mpr hπ.not_isUnit)
    obtain ⟨⟨a, ⟨b, hb⟩⟩, hπ_eq⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl π
    let B := Localization.Away b
    haveI : IsDomain B :=
      IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors
        (fun h => hb (h ▸ p.asIdeal.zero_mem)))
    haveI : Algebra.FiniteType k B :=
      Algebra.FiniteType.trans (R := k) (S := A') (A := B) inferInstance inferInstance
    let q : Ideal B := Ideal.map (algebraMap A' B) p.asIdeal
    haveI hq_prime : q.IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint (.powers b) B p.asIdeal p.2 (by
        rw [Set.disjoint_left]
        rintro _ ⟨n, rfl⟩ hmem
        exact hb (p.2.mem_of_pow_mem n hmem))
    letI : Algebra B S :=
      (IsLocalization.lift (M := .powers b) (g := algebraMap A' S) (by
        rintro ⟨_, n, rfl⟩
        change IsUnit (algebraMap A' S (b ^ n))
        rw [map_pow]
        exact (IsLocalization.map_units S ⟨b, hb⟩).pow n)).toAlgebra
    haveI : IsScalarTower A' B S := IsScalarTower.of_algebraMap_eq' <| by
      ext x; simp [RingHom.algebraMap_toAlgebra, IsLocalization.lift_eq]
    haveI : IsScalarTower k A' S := inferInstance
    haveI : IsScalarTower k B S := IsScalarTower.of_algebraMap_eq fun c => by
      rw [IsScalarTower.algebraMap_apply k A' B, ← IsScalarTower.algebraMap_apply A' B S,
        ← IsScalarTower.algebraMap_apply k A' S]
    have hq_comap : q.comap (algebraMap A' B) = p.asIdeal := by
      ext x
      constructor
      · intro hx
        change algebraMap A' B x ∈ Ideal.map (algebraMap A' B) p.asIdeal at hx
        obtain ⟨⟨⟨r, hr⟩, ⟨_, n, rfl⟩⟩, heq⟩ :=
          (IsLocalization.mem_map_algebraMap_iff (.powers b) B).mp hx
        have heq' : algebraMap A' B (b ^ n * x) = algebraMap A' B r := by
          simpa [map_mul, mul_comm] using heq
        obtain ⟨⟨_, m, rfl⟩, hmul⟩ := (IsLocalization.eq_iff_exists (.powers b) B).mp heq'
        have hmem : b ^ (m + n) * x ∈ p.asIdeal := by
          have : b ^ m * (b ^ n * x) = b ^ m * r := hmul
          rw [pow_add, mul_assoc, this]
          exact p.asIdeal.mul_mem_left _ hr
        rcases p.2.mem_or_mem hmem with hbn | hxp
        · exact absurd (p.2.mem_of_pow_mem (m + n) hbn) hb
        · exact hxp
      · intro hx; exact Ideal.mem_map_of_mem _ hx
    haveI : IsLocalization.AtPrime S q :=
      { map_units := fun ⟨y, hy⟩ => by
          obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, hy_eq⟩ := IsLocalization.mk'_surjective (.powers b) y
          have hr_not : r ∈ p.asIdeal.primeCompl := by
            intro hr
            apply hy
            have h1 : algebraMap A' B r ∈ q := Ideal.mem_map_of_mem _ hr
            have h2 : y * algebraMap A' B (b ^ n) = algebraMap A' B r := by
              rw [← hy_eq, IsLocalization.mk'_spec]
            have hu : IsUnit (algebraMap A' B (b ^ n)) :=
              IsLocalization.map_units B (⟨b ^ n, n, rfl⟩ : Submonoid.powers b)
            obtain ⟨u, hu_eq⟩ := hu
            have : y = algebraMap A' B r * ((u⁻¹ : Bˣ) : B) := by
              rw [← h2, ← hu_eq, mul_assoc, Units.mul_inv, mul_one]
            rw [this]; exact q.mul_mem_right _ h1
          have hmul : algebraMap B S y * algebraMap A' S (b ^ n) = algebraMap A' S r := by
            rw [IsScalarTower.algebraMap_apply A' B S (b ^ n), IsScalarTower.algebraMap_apply A' B S r,
              ← map_mul, ← hy_eq, IsLocalization.mk'_spec]
          have hr_u : IsUnit (algebraMap A' S r) := IsLocalization.map_units S ⟨r, hr_not⟩
          have hb_u : IsUnit (algebraMap A' S (b ^ n)) := by
            rw [map_pow]; exact (IsLocalization.map_units S ⟨b, hb⟩).pow n
          have : algebraMap B S y = algebraMap A' S r * ↑hb_u.unit⁻¹ := by
            rw [← hmul, mul_assoc, IsUnit.mul_val_inv, mul_one]
          rw [this]; exact hr_u.mul hb_u.unit⁻¹.isUnit
        surj := fun z => by
          obtain ⟨⟨r, ⟨t, ht⟩⟩, hz⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl z
          refine ⟨⟨algebraMap A' B r, ⟨algebraMap A' B t, fun hmem => ht (by
            rw [← hq_comap]; exact hmem)⟩⟩, ?_⟩
          have h1 : z * algebraMap A' S t = algebraMap A' S r := by
            rw [← hz, IsLocalization.mk'_spec]
          simpa [IsScalarTower.algebraMap_apply A' B S] using h1
        exists_of_eq := fun {y₁ y₂} hy => by
          obtain ⟨⟨r₁, ⟨_, n₁, rfl⟩⟩, hy₁⟩ := IsLocalization.mk'_surjective (.powers b) y₁
          obtain ⟨⟨r₂, ⟨_, n₂, rfl⟩⟩, hy₂⟩ := IsLocalization.mk'_surjective (.powers b) y₂
          have hS : algebraMap A' S (b ^ n₂ * r₁) = algebraMap A' S (b ^ n₁ * r₂) := by
            simp only [map_mul, IsScalarTower.algebraMap_apply A' B S]
            have h1 : algebraMap B S (algebraMap A' B r₁) =
                algebraMap B S y₁ * algebraMap B S (algebraMap A' B (b ^ n₁)) := by
              rw [← map_mul, ← hy₁, IsLocalization.mk'_spec]
            have h2 : algebraMap B S (algebraMap A' B r₂) =
                algebraMap B S y₂ * algebraMap B S (algebraMap A' B (b ^ n₂)) := by
              rw [← map_mul, ← hy₂, IsLocalization.mk'_spec]
            rw [h1, h2, hy]; ring
          obtain ⟨⟨t, ht⟩, hteq⟩ := (IsLocalization.eq_iff_exists p.asIdeal.primeCompl S).mp hS
          refine ⟨⟨algebraMap A' B t, fun hmem => ht (by rw [← hq_comap]; exact hmem)⟩, ?_⟩
          have hB : algebraMap A' B (t * (b ^ n₂ * r₁)) = algebraMap A' B (t * (b ^ n₁ * r₂)) :=
            congrArg (algebraMap A' B) hteq
          have h1 : algebraMap A' B r₁ = y₁ * algebraMap A' B (b ^ n₁) := by
            rw [← hy₁, IsLocalization.mk'_spec]
          have h2 : algebraMap A' B r₂ = y₂ * algebraMap A' B (b ^ n₂) := by
            rw [← hy₂, IsLocalization.mk'_spec]
          simp only [map_mul, h1, h2] at hB
          have hb_u : IsUnit (algebraMap A' B (b ^ n₁) * algebraMap A' B (b ^ n₂)) :=
            (IsLocalization.map_units B (⟨b ^ n₁, n₁, rfl⟩ : Submonoid.powers b)).mul
              (IsLocalization.map_units B (⟨b ^ n₂, n₂, rfl⟩ : Submonoid.powers b))
          apply mul_right_cancel₀ hb_u.ne_zero
          linear_combination hB }
    let πB : B := IsLocalization.mk' B a ⟨b, Submonoid.mem_powers b⟩
    have hπB_map : algebraMap B S πB = π := by
      rw [← hπ_eq, IsLocalization.eq_mk'_iff_mul_eq]
      have h1 : algebraMap B S (algebraMap A' B b) = algebraMap A' S b :=
        (IsScalarTower.algebraMap_apply A' B S b).symm
      rw [← h1, ← map_mul, IsLocalization.mk'_spec B a ⟨b, Submonoid.mem_powers b⟩]
      exact (IsScalarTower.algebraMap_apply A' B S a).symm
    -- Map `k[X] →ₐ[k] B` sending `X ↦ πB`.
    let f₀ : Polynomial k →ₐ[k] B := Polynomial.aeval πB
    algebraize [f₀.toRingHom]
    haveI : IsScalarTower k (Polynomial k) B := IsScalarTower.of_algebraMap_eq' f₀.comp_algebraMap.symm
    letI : Algebra (Polynomial k) S := ((algebraMap B S).comp f₀.toRingHom).toAlgebra
    haveI : IsScalarTower (Polynomial k) B S := IsScalarTower.of_algebraMap_eq' rfl
    haveI : IsScalarTower k (Polynomial k) S := IsScalarTower.of_algebraMap_eq fun c => by
      change algebraMap k S c = algebraMap B S (f₀ (algebraMap k (Polynomial k) c))
      rw [f₀.commutes, IsScalarTower.algebraMap_apply k B S]
    let m₀ : Ideal (Polynomial k) := Ideal.span {Polynomial.X}
    haveI hm₀_max : m₀.IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
    have hX_map : algebraMap (Polynomial k) S Polynomial.X = π := by
      change algebraMap B S (f₀ Polynomial.X) = π
      simpa [f₀] using hπB_map
    have heval_unit : ∀ h : Polynomial k, h ∈ m₀.primeCompl →
        IsUnit (algebraMap (Polynomial k) S h) := by
      intro h hh
      have hc0 : h.coeff 0 ≠ 0 := by
        intro h0
        exact hh (Ideal.mem_span_singleton.mpr (Polynomial.X_dvd_iff.mpr h0))
      have hsplit : h = Polynomial.X * h.divX + Polynomial.C (h.coeff 0) := by
        simpa [add_comm, mul_comm] using (Polynomial.X_mul_divX_add h).symm
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hmem
      have : algebraMap (Polynomial k) S (Polynomial.C (h.coeff 0)) ∈ IsLocalRing.maximalIdeal S := by
        have h1 : algebraMap (Polynomial k) S h =
            π * algebraMap (Polynomial k) S h.divX +
            algebraMap (Polynomial k) S (Polynomial.C (h.coeff 0)) := by
          conv_lhs => rw [hsplit]
          rw [map_add, map_mul, hX_map]
        have h2 : π * algebraMap (Polynomial k) S h.divX ∈ IsLocalRing.maximalIdeal S :=
          Ideal.mul_mem_right _ _ hπ_mem
        have hsub := (IsLocalRing.maximalIdeal S).sub_mem hmem h2
        rwa [h1, add_sub_cancel_left] at hsub
      have hu : IsUnit (algebraMap (Polynomial k) S (Polynomial.C (h.coeff 0))) := by
        change IsUnit (algebraMap (Polynomial k) S (algebraMap k (Polynomial k) (h.coeff 0)))
        rw [← IsScalarTower.algebraMap_apply k (Polynomial k) S]
        exact (IsUnit.mk0 (h.coeff 0) hc0).map (algebraMap k S)
      exact (IsLocalRing.notMem_maximalIdeal.mpr hu) this
    have hinj_poly_S : Function.Injective (algebraMap (Polynomial k) S) := by
      rw [injective_iff_map_eq_zero]
      intro h hh
      by_contra hne
      have hfactor : ∀ n : ℕ, ∀ f : Polynomial k, f ≠ 0 → f.natDegree ≤ n →
          algebraMap (Polynomial k) S f ≠ 0 := by
        intro n
        induction n with
        | zero =>
          intro f hf hdeg
          rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)] at hf ⊢
          have hc : f.coeff 0 ≠ 0 := fun h0 => hf (by simp [h0])
          change algebraMap (Polynomial k) S (algebraMap k (Polynomial k) (f.coeff 0)) ≠ 0
          rw [← IsScalarTower.algebraMap_apply k (Polynomial k) S]
          exact ((IsUnit.mk0 (f.coeff 0) hc).map (algebraMap k S)).ne_zero
        | succ n ih =>
          intro f hf hdeg
          by_cases h0 : f.coeff 0 = 0
          · obtain ⟨g, hg⟩ := Polynomial.X_dvd_iff.mpr h0
            have hg0 : g ≠ 0 := fun h => hf (by rw [hg, h, mul_zero])
            have hgdeg : g.natDegree ≤ n := by
              rw [hg, Polynomial.natDegree_X_mul hg0] at hdeg; omega
            rw [hg, map_mul, hX_map]
            exact mul_ne_zero hπ0 (ih g hg0 hgdeg)
          · exact (heval_unit f (fun hm =>
              h0 (Polynomial.X_dvd_iff.mp (Ideal.mem_span_singleton.mp hm)))).ne_zero
      exact hfactor h.natDegree h hne le_rfl hh
    have hm₀_sub : ∀ h ∈ m₀.primeCompl, algebraMap (Polynomial k) B h ∈ q.primeCompl := by
      intro h hh hmem
      have hu := heval_unit h hh
      have hnm : algebraMap B S (algebraMap (Polynomial k) B h) ∈ IsLocalRing.maximalIdeal S := by
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q S]
        exact Ideal.mem_map_of_mem _ hmem
      exact IsLocalRing.notMem_maximalIdeal.mpr hu hnm
    haveI hq_over : q.LiesOver m₀ := ⟨by
      refine hm₀_max.eq_of_le (Ideal.comap_ne_top (algebraMap (Polynomial k) B) hq_prime.ne_top) ?_
      rw [Ideal.span_singleton_le_iff_mem]
      change f₀ Polynomial.X ∈ q
      rw [show f₀ Polynomial.X = πB by simp [f₀]]
      by_contra hnot
      exact hπ.not_isUnit (hπB_map ▸ IsLocalization.map_units S (⟨πB, hnot⟩ : q.primeCompl))⟩
    let R₀ := Localization.AtPrime m₀
    let P := Localization (Algebra.algebraMapSubmonoid B m₀.primeCompl)
    letI : Algebra R₀ S :=
      (IsLocalization.lift (M := m₀.primeCompl) (g := algebraMap (Polynomial k) S)
        (fun y => heval_unit y.1 y.2)).toAlgebra
    let fPS : P →ₐ[B] S :=
      IsLocalization.liftAlgHom (M := Algebra.algebraMapSubmonoid B m₀.primeCompl)
        (f := Algebra.ofId B S) (by
          rintro ⟨_, x, hx, rfl⟩; exact heval_unit x hx)
    algebraize [fPS.toRingHom]
    haveI : IsScalarTower (Polynomial k) R₀ S := IsScalarTower.of_algebraMap_eq' <|
      RingHom.ext fun x => by simp [RingHom.algebraMap_toAlgebra, IsLocalization.lift_eq]
    haveI : IsScalarTower R₀ P S := IsScalarTower.of_algebraMap_eq' <| by
      apply IsLocalization.ringHom_ext m₀.primeCompl
      simp only [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
      rw [IsScalarTower.algebraMap_eq (Polynomial k) B P, ← RingHom.comp_assoc,
        show (algebraMap P S).comp (algebraMap B P) = algebraMap B S from fPS.comp_algebraMap,
        ← IsScalarTower.algebraMap_eq (Polynomial k) B S]
    haveI : IsScalarTower k R₀ S := IsScalarTower.of_algebraMap_eq' <|
      RingHom.ext fun c => by
        change algebraMap k S c = algebraMap R₀ S (algebraMap k R₀ c)
        rw [IsScalarTower.algebraMap_apply k (Polynomial k) R₀,
          ← IsScalarTower.algebraMap_apply (Polynomial k) R₀ S,
          ← IsScalarTower.algebraMap_apply k (Polynomial k) S]
    haveI : Algebra.FormallySmooth k R₀ :=
      Algebra.FormallySmooth.comp k (Polynomial k) R₀
    haveI : Algebra.FiniteType (Polynomial k) B :=
      Algebra.FiniteType.of_restrictScalars_finiteType k (Polynomial k) B
    haveI : Algebra.FinitePresentation (Polynomial k) B :=
      Algebra.FinitePresentation.of_finiteType.mp inferInstance
    haveI : Algebra.FinitePresentation R₀ P := by
      haveI : Algebra.IsPushout (Polynomial k) R₀ B P :=
        .symm <| Algebra.isPushout_of_isLocalization m₀.primeCompl _ _ _
      let ePush := Algebra.IsPushout.equiv (Polynomial k) R₀ B P
      refine Algebra.FinitePresentation.equiv (R := R₀) (A := TensorProduct (Polynomial k) R₀ B) (B := P) ?_
      exact
        { toFun := ePush
          invFun := ePush.symm
          left_inv := ePush.left_inv
          right_inv := ePush.right_inv
          map_mul' := ePush.map_mul
          map_add' := ePush.map_add
          commutes' := ePush.commutes }
    haveI : IsLocalization (Algebra.algebraMapSubmonoid P q.primeCompl) S :=
      IsLocalization.isLocalization_of_submonoid_le P S
        (Algebra.algebraMapSubmonoid B m₀.primeCompl) q.primeCompl
        (by rintro _ ⟨x, hx, rfl⟩; exact hm₀_sub x hx)
    have hinj_R₀_S : Function.Injective (algebraMap R₀ S) := by
      rw [injective_iff_map_eq_zero]
      intro r hr
      obtain ⟨⟨u, ⟨v, hv⟩⟩, rfl⟩ := IsLocalization.mk'_surjective m₀.primeCompl r
      dsimp only at hr ⊢
      have hu : algebraMap (Polynomial k) S u = 0 := by
        have h := congrArg (fun x => x * algebraMap (Polynomial k) S v) hr
        simp only [zero_mul] at h
        have hspec : IsLocalization.mk' R₀ u ⟨v, hv⟩ * algebraMap (Polynomial k) R₀ v =
            algebraMap (Polynomial k) R₀ u :=
          IsLocalization.mk'_spec R₀ u ⟨v, hv⟩
        rw [IsScalarTower.algebraMap_apply (Polynomial k) R₀ S v,
          ← map_mul (algebraMap R₀ S), hspec,
          ← IsScalarTower.algebraMap_apply (Polynomial k) R₀ S u] at h
        exact h
      have hu0 : u = 0 := hinj_poly_S (hu.trans (map_zero _).symm)
      simp [hu0]
    haveI : IsDomain R₀ := IsLocalization.isDomain_localization (Ideal.primeCompl_le_nonZeroDivisors _)
    haveI : IsDiscreteValuationRing R₀ :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (Polynomial k)
        (by
          intro h
          have : Polynomial.X ∈ (⊥ : Ideal (Polynomial k)) :=
            h ▸ Ideal.subset_span (Set.mem_singleton Polynomial.X)
          exact Polynomial.X_ne_zero this) R₀
    haveI : Module.Flat R₀ S :=
      (IsDedekindDomain.flat_iff_torsion_eq_bot).mpr <| by
        rw [eq_bot_iff]
        intro s hs
        have hs' : ∃ r : nonZeroDivisors R₀, r • s = 0 := hs
        obtain ⟨r, hr⟩ := hs'
        have hr0 : (r : R₀) ≠ 0 := nonZeroDivisors.ne_zero r.2
        have hmul : algebraMap R₀ S (r : R₀) * s = 0 := by
          have hr' : (r : R₀) • s = 0 := hr
          rwa [Algebra.smul_def] at hr'
        have h1 : algebraMap R₀ S r ≠ 0 := fun h => hr0 (hinj_R₀_S (h.trans (map_zero _).symm))
        exact (mul_eq_zero.mp hmul).resolve_left h1
    haveI : IsLocalHom (algebraMap R₀ S) := by
      refine ⟨fun r hr => ?_⟩
      by_contra hnu
      have hmem : r ∈ IsLocalRing.maximalIdeal R₀ := (IsLocalRing.mem_maximalIdeal r).mpr hnu
      have hX_R₀ : IsLocalRing.maximalIdeal R₀ = Ideal.span {algebraMap (Polynomial k) R₀ Polynomial.X} := by
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m₀ R₀, Ideal.map_span, Set.image_singleton]
      rw [hX_R₀, Ideal.mem_span_singleton] at hmem
      obtain ⟨t, ht⟩ := hmem
      have hmap : algebraMap R₀ S r = π * algebraMap R₀ S t := by
        rw [ht, map_mul, ← IsScalarTower.algebraMap_apply (Polynomial k) R₀ S, hX_map]
      have hmemS : algebraMap R₀ S r ∈ IsLocalRing.maximalIdeal S := by
        rw [hmap]; exact Ideal.mul_mem_right _ _ hπ_mem
      exact IsLocalRing.notMem_maximalIdeal.mpr hr hmemS
    -- Show `ResidueField R₀ ⊗[R₀] S ≃ₐ[ResidueField R₀] ResidueField S`, smooth by `of_perfectField`.
    have hmax_map : (IsLocalRing.maximalIdeal R₀).map (algebraMap R₀ S) =
        IsLocalRing.maximalIdeal S := by
      have hX_R₀ : IsLocalRing.maximalIdeal R₀ =
          Ideal.span {algebraMap (Polynomial k) R₀ Polynomial.X} := by
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m₀ R₀, Ideal.map_span, Set.image_singleton]
      rw [hX_R₀, Ideal.map_span, Set.image_singleton,
        ← IsScalarTower.algebraMap_apply (Polynomial k) R₀ S, hX_map]
      exact (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ |>.symm
    let eRes : TensorProduct R₀ (IsLocalRing.ResidueField R₀) S ≃ₐ[IsLocalRing.ResidueField R₀]
        IsLocalRing.ResidueField S := by
      let e1 := (Algebra.TensorProduct.comm R₀ (IsLocalRing.ResidueField R₀) S).toRingEquiv
      let e2 := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S (IsLocalRing.maximalIdeal R₀)).symm.toRingEquiv
      let e3 : (S ⧸ (IsLocalRing.maximalIdeal R₀).map (algebraMap R₀ S)) ≃+*
          IsLocalRing.ResidueField S := Ideal.quotEquivOfEq hmax_map
      let eRing := e1.trans (e2.trans e3)
      refine { toRingEquiv := eRing, commutes' := fun x => ?_ }
      obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
      change e3 (e2 (1 ⊗ₜ IsLocalRing.residue R₀ r)) =
        IsLocalRing.ResidueField.map (algebraMap R₀ S) (IsLocalRing.residue R₀ r)
      have he2 : e2 (1 ⊗ₜ IsLocalRing.residue R₀ r) =
          Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R₀).map (algebraMap R₀ S)) (algebraMap R₀ S r) := by
        apply (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S (IsLocalRing.maximalIdeal R₀)).injective
        have hsymm : (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S (IsLocalRing.maximalIdeal R₀))
            (e2 (1 ⊗ₜ IsLocalRing.residue R₀ r)) = 1 ⊗ₜ IsLocalRing.residue R₀ r :=
          (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S (IsLocalRing.maximalIdeal R₀)).apply_symm_apply _
        rw [hsymm]
        change (1 : S) ⊗ₜ[R₀] IsLocalRing.residue R₀ r =
          (algebraMap R₀ S r) ⊗ₜ[R₀] (1 : IsLocalRing.ResidueField R₀)
        have htmul := (TensorProduct.smul_tmul (R := R₀) r (1 : S) (1 : IsLocalRing.ResidueField R₀)).symm
        simpa [Algebra.smul_def] using htmul
      rw [he2, IsLocalRing.ResidueField.map_residue]
      rfl
    haveI : PerfectField (IsLocalRing.ResidueField R₀) := by
      have hsurj : Function.Surjective (algebraMap k (IsLocalRing.ResidueField R₀)) := by
        intro x
        obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
        obtain ⟨⟨f, ⟨g, hg⟩⟩, rfl⟩ := IsLocalization.mk'_surjective m₀.primeCompl r
        dsimp only
        have hc0 : g.coeff 0 ≠ 0 := fun h0 =>
          hg (Ideal.mem_span_singleton.mpr (Polynomial.X_dvd_iff.mpr h0))
        refine ⟨f.coeff 0 * (g.coeff 0)⁻¹, ?_⟩
        have hf_eq : IsLocalRing.residue R₀ (algebraMap (Polynomial k) R₀ f) =
            IsLocalRing.residue R₀ (algebraMap (Polynomial k) R₀ (Polynomial.C (f.coeff 0))) := by
          rw [eq_comm, ← sub_eq_zero, ← map_sub, ← map_sub, IsLocalRing.residue_eq_zero_iff]
          rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m₀ R₀]
          refine Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton.mpr ?_)
          rw [Polynomial.X_dvd_iff]; simp
        have hg_eq : IsLocalRing.residue R₀ (algebraMap (Polynomial k) R₀ g) =
            IsLocalRing.residue R₀ (algebraMap (Polynomial k) R₀ (Polynomial.C (g.coeff 0))) := by
          rw [eq_comm, ← sub_eq_zero, ← map_sub, ← map_sub, IsLocalRing.residue_eq_zero_iff]
          rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m₀ R₀]
          refine Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton.mpr ?_)
          rw [Polynomial.X_dvd_iff]; simp
        have hmul := congrArg (IsLocalRing.residue R₀) (IsLocalization.mk'_spec R₀ f ⟨g, hg⟩)
        rw [map_mul, hf_eq, hg_eq] at hmul
        have hgu : IsLocalRing.residue R₀ (algebraMap (Polynomial k) R₀ (Polynomial.C (g.coeff 0))) ≠ 0 := by
          have : algebraMap (Polynomial k) R₀ (Polynomial.C (g.coeff 0)) = algebraMap k R₀ (g.coeff 0) :=
            (IsScalarTower.algebraMap_apply k (Polynomial k) R₀ _).symm
          rw [this]
          exact ((IsUnit.mk0 (g.coeff 0) hc0).map (algebraMap k _)).ne_zero
        apply mul_right_cancel₀ hgu
        have hC : ∀ c : k, IsLocalRing.residue R₀ (algebraMap (Polynomial k) R₀ (Polynomial.C c)) =
            algebraMap k (IsLocalRing.ResidueField R₀) c := fun c => by
          change IsLocalRing.residue R₀ (algebraMap (Polynomial k) R₀ (algebraMap k (Polynomial k) c)) = _
          rw [← IsScalarTower.algebraMap_apply k (Polynomial k) R₀]; rfl
        rw [hC, hC] at hmul
        rw [hC, map_mul, mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, mul_one]
        exact hmul.symm
      let eK : k ≃+* IsLocalRing.ResidueField R₀ :=
        RingEquiv.ofBijective (algebraMap k _) ⟨(algebraMap k _).injective, hsurj⟩
      refine ⟨fun {f} hf => ?_⟩
      have hirr : Irreducible (f.map eK.symm.toRingHom) :=
        (MulEquiv.irreducible_iff (Polynomial.mapEquiv eK.symm).toMulEquiv).mpr hf
      have hsep := (PerfectField.separable_of_irreducible hirr).map (f := eK.toRingHom)
      rwa [Polynomial.map_map, RingEquiv.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
        RingEquiv.comp_symm, Polynomial.map_id] at hsep
    haveI : Algebra.FiniteType k (IsLocalRing.ResidueField S) := by
      haveI hp_max : p.asIdeal.IsMaximal :=
        Ring.DimensionLEOne.maximalOfPrime hp p.2
      have hsurj : Function.Surjective (fun a : A' => IsLocalRing.residue S (algebraMap A' S a)) := by
        intro x
        obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective x
        obtain ⟨⟨u, ⟨v, hv⟩⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl s
        dsimp only
        letI : Field (A' ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
        have hv0 : Ideal.Quotient.mk p.asIdeal v ≠ 0 := fun h0 =>
          hv (Ideal.Quotient.eq_zero_iff_mem.mp h0)
        obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective
          ((Ideal.Quotient.mk p.asIdeal u) * (Ideal.Quotient.mk p.asIdeal v)⁻¹)
        refine ⟨w, ?_⟩
        have hrel : w * v - u ∈ p.asIdeal := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hw, mul_assoc]
          have h1 : (Ideal.Quotient.mk p.asIdeal v)⁻¹ * Ideal.Quotient.mk p.asIdeal v = 1 :=
            inv_mul_cancel₀ hv0
          rw [h1, mul_one, sub_self]
        have hrelS : algebraMap A' S (w * v - u) ∈ IsLocalRing.maximalIdeal S := by
          rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal S]
          exact Ideal.mem_map_of_mem _ hrel
        have hres0 : IsLocalRing.residue S (algebraMap A' S (w * v - u)) = 0 :=
          (IsLocalRing.residue_eq_zero_iff _).mpr hrelS
        rw [map_sub (algebraMap A' S), map_mul (algebraMap A' S),
          map_sub (IsLocalRing.residue S), map_mul (IsLocalRing.residue S), sub_eq_zero] at hres0
        have hvu : IsLocalRing.residue S (algebraMap A' S v) ≠ 0 :=
          ((IsLocalization.map_units S ⟨v, hv⟩).map (IsLocalRing.residue S)).ne_zero
        apply mul_right_cancel₀ hvu
        rw [show IsLocalRing.residue S (algebraMap A' S w) *
            IsLocalRing.residue S (algebraMap A' S v) =
            IsLocalRing.residue S (algebraMap A' S u) from hres0]
        rw [← map_mul, IsLocalization.mk'_spec S u ⟨v, hv⟩]
      exact Algebra.FiniteType.of_surjective
        { toRingHom := (IsLocalRing.residue S).comp (algebraMap A' S)
          commutes' := fun c => by
            change IsLocalRing.residue S (algebraMap A' S (algebraMap k A' c)) =
              algebraMap k (IsLocalRing.ResidueField S) c
            rw [← IsScalarTower.algebraMap_apply k A' S]
            rfl } hsurj
    haveI : Algebra.FiniteType (IsLocalRing.ResidueField R₀) (IsLocalRing.ResidueField S) :=
      Algebra.FiniteType.of_restrictScalars_finiteType k (IsLocalRing.ResidueField R₀)
        (IsLocalRing.ResidueField S)
    haveI : Algebra.FormallySmooth (IsLocalRing.ResidueField R₀) (IsLocalRing.ResidueField S) :=
      Algebra.FormallySmooth.of_perfectField
    haveI : Algebra.FormallySmooth (IsLocalRing.ResidueField R₀)
        (TensorProduct R₀ (IsLocalRing.ResidueField R₀) S) :=
      Algebra.FormallySmooth.of_equiv eRes.symm
    haveI : Algebra.FormallySmooth R₀ S :=
      Algebra.FormallySmooth.of_formallySmooth_residueField_tensor
        (R := R₀) (S := S) (P := P) (Algebra.algebraMapSubmonoid P q.primeCompl)
    exact Algebra.FormallySmooth.comp k R₀ S

/-! ### Module 4: Conductor & localization isomorphism -/

lemma exists_conductor_bijective_localization
    {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
    (hfin : Module.Finite A (integralClosure A K)) :
    ∃ d : A, d ≠ 0 ∧
      Function.Bijective (IsLocalization.Away.map (S := Localization.Away d)
        (Q := Localization.Away (algebraMap A (integralClosure A K) d))
        (algebraMap A (integralClosure A K)) d) := by
  obtain ⟨s, hs⟩ := hfin.fg_top
  have hden : ∀ x : s, ∃ (a b : A), b ≠ 0 ∧
      (x.1 : K) * algebraMap A K b = algebraMap A K a := by
    intro x
    obtain ⟨⟨a, ⟨b, hb⟩⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) (x.1 : K)
    refine ⟨a, b, nonZeroDivisors.ne_zero hb, ?_⟩
    rw [← h, IsLocalization.mk'_spec K a ⟨b, hb⟩]
  choose a b hb hmul using hden
  let d : A := ∏ x : s, b x
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => hb x
  have hd_mem : ∀ y : integralClosure A K, ∃ c : A,
      algebraMap A (integralClosure A K) c = algebraMap A (integralClosure A K) d * y := by
    intro y
    have hy : y ∈ Submodule.span A (s : Set (integralClosure A K)) := hs.symm ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · intro x hx
      let xs : s := ⟨x, hx⟩
      let rest : A := ∏ z ∈ Finset.univ.erase xs, b z
      refine ⟨a xs * rest, ?_⟩
      apply Subtype.ext
      change algebraMap A K (a xs * rest) = algebraMap A K d * (x : K)
      have hd_eq : d = b xs * rest := (Finset.mul_prod_erase Finset.univ b (Finset.mem_univ xs)).symm
      rw [hd_eq, map_mul, map_mul]
      calc algebraMap A K (a xs) * algebraMap A K rest
          = ((x : K) * algebraMap A K (b xs)) * algebraMap A K rest := by rw [hmul xs]
        _ = (algebraMap A K (b xs) * algebraMap A K rest) * (x : K) := by ring
    · exact ⟨0, by simp⟩
    · rintro y₁ y₂ _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
      exact ⟨c₁ + c₂, by rw [map_add, mul_add, hc₁, hc₂]⟩
    · rintro r y₁ _ ⟨c₁, hc₁⟩
      refine ⟨r * c₁, ?_⟩
      rw [map_mul, Algebra.smul_def, hc₁]
      ring
  let φL := IsLocalization.Away.map (S := Localization.Away d)
    (Q := Localization.Away (algebraMap A (integralClosure A K) d))
    (algebraMap A (integralClosure A K)) d
  have hφL_eq : ∀ u : A, φL (algebraMap A (Localization.Away d) u) =
      algebraMap (integralClosure A K)
        (Localization.Away (algebraMap A (integralClosure A K) d))
        (algebraMap A (integralClosure A K) u) := fun u => by
    simp [φL, IsLocalization.Away.map, IsLocalization.map_eq]
  have hinj : Function.Injective (algebraMap A (integralClosure A K)) :=
    fun x y h => IsFractionRing.injective A K (congrArg Subtype.val h)
  refine ⟨d, hd0, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨⟨u₁, ⟨v₁, hv₁⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (.powers d) x
    obtain ⟨n₁, rfl⟩ := hv₁
    obtain ⟨⟨u₂, ⟨v₂, hv₂⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (.powers d) y
    obtain ⟨n₂, rfl⟩ := hv₂
    have hmap : ∀ (u : A) (n : ℕ),
        φL (IsLocalization.mk' (Localization.Away d) u (⟨d ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers d)) =
        IsLocalization.mk' (Localization.Away (algebraMap A (integralClosure A K) d))
          (algebraMap A (integralClosure A K) u)
          (⟨(algebraMap A (integralClosure A K) d) ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (algebraMap A (integralClosure A K) d)) := by
      intro u n
      rw [IsLocalization.eq_mk'_iff_mul_eq]
      have hspec := IsLocalization.mk'_spec (Localization.Away d) u (⟨d ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers d)
      rw [show algebraMap (integralClosure A K) _ ((algebraMap A (integralClosure A K) d) ^ n) =
          φL (algebraMap A (Localization.Away d) (d ^ n)) from by
            simp only [hφL_eq, map_pow]]
      rw [← map_mul, hspec, hφL_eq]
    dsimp only at hxy
    rw [hmap, hmap, IsLocalization.mk'_eq_iff_eq,
      IsLocalization.eq_iff_exists (.powers (algebraMap A (integralClosure A K) d))
        (Localization.Away (algebraMap A (integralClosure A K) d))] at hxy
    obtain ⟨⟨_, ⟨k, rfl⟩⟩, hw_eq⟩ := hxy
    have hw_eq' : algebraMap A (integralClosure A K) (d ^ k * (d ^ n₂ * u₁)) =
        algebraMap A (integralClosure A K) (d ^ k * (d ^ n₁ * u₂)) := by
      simpa [map_mul, map_pow] using hw_eq
    have heqA : d ^ k * (d ^ n₂ * u₁) = d ^ k * (d ^ n₁ * u₂) := hinj hw_eq'
    rw [IsLocalization.mk'_eq_iff_eq, IsLocalization.eq_iff_exists (.powers d) (Localization.Away d)]
    exact ⟨(⟨d ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers d), heqA⟩
  · intro z
    obtain ⟨⟨y, ⟨v, hv⟩⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (.powers (algebraMap A (integralClosure A K) d)) z
    obtain ⟨n, rfl⟩ := hv
    obtain ⟨c, hc⟩ := hd_mem y
    refine ⟨IsLocalization.mk' (Localization.Away d) c (⟨d ^ (n + 1), ⟨n + 1, rfl⟩⟩ : Submonoid.powers d), ?_⟩
    rw [IsLocalization.eq_mk'_iff_mul_eq]
    have hspec := IsLocalization.mk'_spec (Localization.Away d) c (⟨d ^ (n + 1), ⟨n + 1, rfl⟩⟩ : Submonoid.powers d)
    haveI : IsDomain (Localization.Away (algebraMap A (integralClosure A K) d)) :=
      IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors
        (fun h => hd0 (hinj (h.trans (map_zero _).symm))))
    have hd_unit : IsUnit (algebraMap (integralClosure A K)
        (Localization.Away (algebraMap A (integralClosure A K) d))
        (algebraMap A (integralClosure A K) d)) :=
      IsLocalization.map_units _
        (⟨algebraMap A (integralClosure A K) d, Submonoid.mem_powers _⟩ :
          Submonoid.powers (algebraMap A (integralClosure A K) d))
    apply mul_right_cancel₀ hd_unit.ne_zero
    calc φL (IsLocalization.mk' (Localization.Away d) c (⟨d ^ (n + 1), ⟨n + 1, rfl⟩⟩ : Submonoid.powers d)) *
          algebraMap (integralClosure A K) _ ((algebraMap A (integralClosure A K) d) ^ n) *
          algebraMap (integralClosure A K) _ (algebraMap A (integralClosure A K) d)
        = φL (IsLocalization.mk' (Localization.Away d) c (⟨d ^ (n + 1), ⟨n + 1, rfl⟩⟩ : Submonoid.powers d)) *
          φL (algebraMap A (Localization.Away d) (d ^ (n + 1))) := by
            rw [mul_assoc, ← map_mul, ← map_pow, ← map_mul, ← pow_succ, hφL_eq]
      _ = φL (algebraMap A (Localization.Away d) c) := by rw [← map_mul, hspec]
      _ = algebraMap (integralClosure A K) _ (algebraMap A (integralClosure A K) d * y) := by
            rw [hφL_eq, hc]
      _ = algebraMap (integralClosure A K) _ y *
          algebraMap (integralClosure A K) _ (algebraMap A (integralClosure A K) d) := by
            rw [map_mul, mul_comm]

/-! ### Module 5: Global normalization `Y := η.normalization`, `f := η.fromNormalization` -/

theorem hasResolution_of_dim_one
    (k : Type) [Field k] [PerfectField k] {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX] [QuasiCompact sX]
    [IsSeparated sX] (hX : topologicalKrullDim X = 1) :
    Scheme.HasResolution sX := by
  let η : Spec X.functionField ⟶ X := X.fromSpecStalk (genericPoint X)
  haveI : QuasiCompact η := inferInstance
  haveI : QuasiSeparated η := inferInstance
  let Y : Scheme.{0} := η.normalization
  let f : Y ⟶ X := η.fromNormalization
  let pt0 : Spec X.functionField := IsLocalRing.closedPoint X.functionField
  haveI hSpecSub : Subsingleton (Spec X.functionField) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum X.functionField))
  have hη_pt : η pt0 = genericPoint X :=
    X.fromSpecStalk_closedPoint (x := genericPoint X)
  have hη_preimage : ∀ (U : X.Opens) [Nonempty U], η ⁻¹ᵁ U = ⊤ := by
    intro U hU
    ext x
    have hx : x = pt0 := Subsingleton.elim x pt0
    subst hx
    have hmem : genericPoint X ∈ U :=
      ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using hU)
    change η pt0 ∈ U ↔ True
    simp [hη_pt, hmem]
  have hnorm_equiv : ∀ (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U],
      ∃ e : Γ(Y, f ⁻¹ᵁ U) ≅ .of (integralClosure Γ(X, U) X.functionField),
        f.app U = CommRingCat.ofHom (algebraMap Γ(X, U) (integralClosure Γ(X, U) X.functionField)) ≫
          e.inv := by
    intro U hU hne
    letI : Algebra Γ(X, U) Γ(Spec X.functionField, η ⁻¹ᵁ U) := (η.app U).hom.toAlgebra
    let eK : Γ(Spec X.functionField, η ⁻¹ᵁ U) ≅ X.functionField :=
      (Spec X.functionField).presheaf.mapIso (eqToIso (hη_preimage U).symm).op ≪≫
        Scheme.ΓSpecIso X.functionField
    have hgU : genericPoint X ∈ U :=
      ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using hne)
    have heK_comm : (η.app U ≫ eK.hom) = X.germToFunctionField U := by
      dsimp [eK, η]
      rw [Scheme.fromSpecStalk_app (x := genericPoint X) hgU]
      simp only [Category.assoc]
      have hres : ((Spec X.functionField).presheaf.map (homOfLE le_top).op ≫
          (Spec X.functionField).presheaf.map (eqToIso (hη_preimage U).symm).op.hom) =
          𝟙 _ := by
        change ((Spec X.functionField).presheaf.map (homOfLE le_top).op ≫
          (Spec X.functionField).presheaf.map (eqToHom (hη_preimage U).symm).op) = 𝟙 _
        rw [← Functor.map_comp]
        have : ((homOfLE (le_top : η ⁻¹ᵁ U ≤ ⊤)).op ≫ (eqToHom (hη_preimage U).symm).op) = 𝟙 _ :=
          Subsingleton.elim _ _
        rw [this]; simp
      rw [reassoc_of% hres, Iso.inv_hom_id, Category.comp_id]
    let eAlg : Γ(Spec X.functionField, η ⁻¹ᵁ U) ≃ₐ[Γ(X, U)] X.functionField :=
      { toRingEquiv := eK.commRingCatIsoToRingEquiv
        commutes' := fun r => congrArg (fun φ : Γ(X, U) ⟶ X.functionField => φ r) heK_comm }
    let eIC : integralClosure Γ(X, U) Γ(Spec X.functionField, η ⁻¹ᵁ U) ≃ₐ[Γ(X, U)]
        integralClosure Γ(X, U) X.functionField :=
      eAlg.mapIntegralClosure
    refine ⟨η.normalizationObjIso hU ≪≫ eIC.toRingEquiv.toCommRingCatIso, ?_⟩
    rw [η.fromNormalization_app hU, Iso.trans_inv, ← Category.assoc]
    congr 1
    ext r
    exact congrArg Subtype.val (eIC.symm.commutes r).symm
  -- 1. `IsIntegral Y` directly from Mathlib!
  haveI : IsIntegral (Spec X.functionField) := inferInstance
  haveI hY_int : IsIntegral Y := inferInstance
  -- 2. `Smooth (f ≫ sX)`.
  haveI hf_smooth : Smooth (f ≫ sX) := by
    have hstab := (RingHom.Smooth.stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.Smooth.holdsForLocalizationAway).left
    rw [HasRingHomProperty.iff_exists_appLE (P := @Smooth) (Q := RingHom.Smooth) hstab]
    intro y
    obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f y)) isOpen_univ
    haveI : Nonempty U := ⟨⟨f y, hyU⟩⟩
    haveI : IsDomain Γ(X, U) := inferInstance
    haveI : IsFractionRing Γ(X, U) X.functionField :=
      AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen X U hU
    letI : Algebra k Γ(X, U) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appLE ⊤ U (by simp)).hom.toAlgebra
    haveI : Algebra.FiniteType k Γ(X, U) := finiteType_sections_of_isAffineOpen sX hU
    have hdimU : ringKrullDim Γ(X, U) = 1 := ringKrullDim_eq_one_of_isAffineOpen sX hX hU
    haveI : Module.Finite Γ(X, U) (integralClosure Γ(X, U) X.functionField) :=
      finite_integralClosure_of_perfectField_dim_one (k := k) hdimU
    haveI : IsDedekindDomain (integralClosure Γ(X, U) X.functionField) :=
      isDedekindDomain_integralClosure_dim_one (k := k) (K := X.functionField) hdimU
    letI : Algebra k (integralClosure Γ(X, U) X.functionField) :=
      ((algebraMap Γ(X, U) (integralClosure Γ(X, U) X.functionField)).comp
        (algebraMap k Γ(X, U))).toAlgebra
    haveI : IsScalarTower k Γ(X, U) (integralClosure Γ(X, U) X.functionField) :=
      IsScalarTower.of_algebraMap_eq' rfl
    haveI : Algebra.FiniteType k (integralClosure Γ(X, U) X.functionField) :=
      Algebra.FiniteType.trans (R := k) (S := Γ(X, U))
        (A := integralClosure Γ(X, U) X.functionField) inferInstance inferInstance
    have hsm_ic : Algebra.Smooth k (integralClosure Γ(X, U) X.functionField) :=
      smooth_of_isDedekindDomain_finiteType
    obtain ⟨e, he⟩ := hnorm_equiv U hU
    let g_all : Γ(Spec (.of k), ⊤) ⟶ Γ(Y, f ⁻¹ᵁ U) := (f ≫ sX).appLE ⊤ (f ⁻¹ᵁ U) (by simp)
    have hsm_app : g_all.hom.Smooth := by
      have hg_eq : ((Scheme.ΓSpecIso (.of k)).inv ≫ g_all) =
          (((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appLE ⊤ U (by simp)) ≫ f.app U) := by
        rw [Category.assoc]; congr 1
        dsimp only [g_all, Scheme.Hom.appLE]
        calc ((f ≫ sX).app ⊤ ≫ Y.presheaf.map (homOfLE (by simp)).op)
            = (sX.app ⊤ ≫ f.app (sX ⁻¹ᵁ ⊤) ≫ Y.presheaf.map (homOfLE (by simp)).op) := by
                rw [Scheme.Hom.comp_app]; exact Category.assoc _ _ _
          _ = (sX.app ⊤ ≫ X.presheaf.map (homOfLE (by simp : U ≤ sX ⁻¹ᵁ ⊤)).op ≫ f.app U) := by
                congr 1; exact (f.c.naturality (homOfLE (by simp : U ≤ sX ⁻¹ᵁ ⊤)).op).symm
          _ = ((sX.app ⊤ ≫ X.presheaf.map (homOfLE (by simp : U ≤ sX ⁻¹ᵁ ⊤)).op) ≫ f.app U) := by
                rw [Category.assoc]
      have hfac : ((Scheme.ΓSpecIso (.of k)).inv ≫ g_all).hom =
          e.inv.hom.comp (algebraMap k (integralClosure Γ(X, U) X.functionField)) := by
        rw [hg_eq, he, ← Category.assoc]
        rfl
      have hsm_comp : ((Scheme.ΓSpecIso (.of k)).inv ≫ g_all).hom.Smooth := by
        rw [hfac]
        exact (RingHom.smooth_algebraMap.mpr hsm_ic).comp
          (RingHom.Smooth.of_bijective e.commRingCatIsoToRingEquiv.symm.bijective)
      have hsm_inv : ((Scheme.ΓSpecIso (.of k)).hom).hom.Smooth :=
        RingHom.Smooth.of_bijective (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.bijective
      rw [show g_all.hom = ((Scheme.ΓSpecIso (.of k)).inv ≫ g_all).hom.comp
          (Scheme.ΓSpecIso (.of k)).hom.hom by
        rw [← CommRingCat.hom_comp, Iso.hom_inv_id_assoc]]
      exact hsm_inv.comp hsm_comp
    exact ⟨⟨⊤, isAffineOpen_top _⟩, ⟨f ⁻¹ᵁ U, hU.preimage f⟩, hyU, by simp, hsm_app⟩
  -- 3. `IsFinite f`, hence `IsProper f`.
  haveI : LocallyOfFiniteType (f ≫ sX) := inferInstance
  haveI : LocallyOfFiniteType f :=
    HasRingHomProperty.of_comp (P := @LocallyOfFiniteType) (Q := RingHom.FiniteType)
      (g := sX)
      (fun {R S T} _ _ _ φ ψ h => by
        algebraize [φ, ψ, ψ.comp φ]
        haveI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
        haveI : Algebra.FiniteType R T := RingHom.finiteType_algebraMap.mp h
        exact RingHom.finiteType_algebraMap.mpr
          (Algebra.FiniteType.of_restrictScalars_finiteType R S T))
      (inferInstance : LocallyOfFiniteType (f ≫ sX))
  haveI hf_fin : IsFinite f :=
    (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType f).mpr ⟨inferInstance, inferInstance⟩
  haveI hf_proper : IsProper f := inferInstance
  -- 4. `Scheme.BirationalOver f (𝟙 X)`.
  have hbir : Scheme.BirationalOver f (𝟙 X) := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    obtain ⟨_, ⟨U, hU, rfl⟩, hx₀U, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x₀) isOpen_univ
    haveI : Nonempty U := ⟨⟨x₀, hx₀U⟩⟩
    haveI : IsDomain Γ(X, U) := inferInstance
    haveI : IsFractionRing Γ(X, U) X.functionField :=
      AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen X U hU
    letI : Algebra k Γ(X, U) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appLE ⊤ U (by simp)).hom.toAlgebra
    haveI : Algebra.FiniteType k Γ(X, U) := finiteType_sections_of_isAffineOpen sX hU
    have hdimU : ringKrullDim Γ(X, U) = 1 := ringKrullDim_eq_one_of_isAffineOpen sX hX hU
    have hfin_ic : Module.Finite Γ(X, U) (integralClosure Γ(X, U) X.functionField) :=
      finite_integralClosure_of_perfectField_dim_one (k := k) hdimU
    obtain ⟨d, hd0, hbij⟩ := exists_conductor_bijective_localization hfin_ic
    let V : X.Opens := X.basicOpen d
    have hV_aff : IsAffineOpen V := hU.basicOpen d
    haveI : IsLocalization.Away d Γ(X, V) := hU.isLocalization_basicOpen d
    let eV : Γ(X, V) ≃ₐ[Γ(X, U)] Localization.Away d :=
      IsLocalization.algEquiv (.powers d) Γ(X, V) (Localization.Away d)
    haveI : IsDomain (Localization.Away d) :=
      IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hd0)
    haveI : IsDomain Γ(X, V) := eV.toRingEquiv.toMulEquiv.isDomain (Localization.Away d)
    have hV_ne : (V : Set X).Nonempty := by
      haveI : Nonempty (Spec Γ(X, V)) := ⟨⟨⊥, Ideal.isPrime_bot⟩⟩
      exact hV_aff.range_fromSpec ▸ Set.range_nonempty _
    have hV_dense : Dense (V : Set X) := V.2.dense hV_ne
    have hW_aff : IsAffineOpen (f ⁻¹ᵁ V) := hV_aff.preimage f
    have hW_ne : ((f ⁻¹ᵁ V : Y.Opens) : Set Y).Nonempty := by
      refine ⟨η.toNormalization pt0, ?_⟩
      change (η.toNormalization ≫ f) pt0 ∈ V
      rw [η.toNormalization_fromNormalization]
      change η pt0 ∈ V
      rw [hη_pt]
      exact ((genericPoint_spec X).mem_open_set_iff V.2).mpr (by simpa using hV_ne)
    have hW_dense : Dense ((f ⁻¹ᵁ V : Y.Opens) : Set Y) := (f ⁻¹ᵁ V).2.dense hW_ne
    obtain ⟨e, he⟩ := hnorm_equiv U hU
    let A' := integralClosure Γ(X, U) X.functionField
    let d' : A' := algebraMap Γ(X, U) A' d
    have hbijV : Function.Bijective (f.app V).hom := by
      haveI : IsLocalization.Away (f.app U d) Γ(Y, Y.basicOpen (f.app U d)) :=
        (hU.preimage f).isLocalization_basicOpen (f.app U d)
      rw [IsAffineOpen.app_basicOpen_eq_away_map f hU (hU.preimage f) d]
      rw [CommRingCat.hom_comp]
      have hiso_bij : Function.Bijective
          (Y.presheaf.map (eqToHom (f.preimage_basicOpen d)).op).hom := by
        haveI : IsIso (Y.presheaf.map (eqToHom (f.preimage_basicOpen d)).op) := inferInstance
        exact (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
      refine hiso_bij.comp ?_
      have hd_eq : e.hom (f.app U d) = d' := by
        have := congrArg (fun φ : Γ(X, U) ⟶ Γ(Y, f ⁻¹ᵁ U) => e.hom (φ d)) he
        simpa [d'] using this
      let toL : Γ(Y, Y.basicOpen (f.app U d)) →+* Localization.Away d' :=
        IsLocalization.Away.lift (f.app U d)
          (g := (algebraMap A' (Localization.Away d')).comp e.hom.hom) (by
            rw [RingHom.comp_apply, hd_eq]
            exact IsLocalization.Away.algebraMap_isUnit d')
      let fromL : Localization.Away d' →+* Γ(Y, Y.basicOpen (f.app U d)) :=
        IsLocalization.Away.lift d'
          (g := (algebraMap Γ(Y, f ⁻¹ᵁ U) Γ(Y, Y.basicOpen (f.app U d))).comp e.inv.hom) (by
            rw [RingHom.comp_apply]
            have hinv_d : e.inv d' = f.app U d := by
              rw [← hd_eq]; exact congrArg (fun φ : Γ(Y, f ⁻¹ᵁ U) ⟶ Γ(Y, f ⁻¹ᵁ U) => φ (f.app U d)) e.hom_inv_id
            rw [hinv_d]
            exact IsLocalization.Away.algebraMap_isUnit (f.app U d))
      let eW : Γ(Y, Y.basicOpen (f.app U d)) ≃+* Localization.Away d' :=
        RingEquiv.ofRingHom toL fromL
          (by
            apply IsLocalization.ringHom_ext (.powers d')
            ext x
            change toL (fromL (algebraMap A' (Localization.Away d') x)) =
              algebraMap A' (Localization.Away d') x
            simp only [fromL, toL, IsLocalization.Away.lift_eq, RingHom.comp_apply]
            exact congrArg (algebraMap A' (Localization.Away d'))
              (congrArg (fun φ : CommRingCat.of A' ⟶ CommRingCat.of A' => φ x) e.inv_hom_id))
          (by
            apply IsLocalization.ringHom_ext (.powers (f.app U d))
            ext y
            change fromL (toL (algebraMap Γ(Y, f ⁻¹ᵁ U) Γ(Y, Y.basicOpen (f.app U d)) y)) =
              algebraMap Γ(Y, f ⁻¹ᵁ U) Γ(Y, Y.basicOpen (f.app U d)) y
            simp only [fromL, toL, IsLocalization.Away.lift_eq, RingHom.comp_apply]
            exact congrArg (algebraMap Γ(Y, f ⁻¹ᵁ U) Γ(Y, Y.basicOpen (f.app U d)))
              (congrArg (fun φ : Γ(Y, f ⁻¹ᵁ U) ⟶ Γ(Y, f ⁻¹ᵁ U) => φ y) e.hom_inv_id))
      have hcomm : eW.toRingHom.comp
          (IsLocalization.Away.map Γ(X, V) Γ(Y, Y.basicOpen (f.app U d)) (f.app U).hom d) =
          (IsLocalization.Away.map (Localization.Away d) (Localization.Away d')
            (algebraMap Γ(X, U) A') d).comp eV.toRingEquiv.toRingHom := by
        apply IsLocalization.ringHom_ext (.powers d)
        ext r
        change toL (IsLocalization.Away.map Γ(X, V) Γ(Y, Y.basicOpen (f.app U d)) (f.app U).hom d
          (algebraMap Γ(X, U) Γ(X, V) r)) =
          IsLocalization.Away.map (Localization.Away d) (Localization.Away d')
            (algebraMap Γ(X, U) A') d (eV.toRingEquiv (algebraMap Γ(X, U) Γ(X, V) r))
        rw [show eV.toRingEquiv (algebraMap Γ(X, U) Γ(X, V) r) =
          algebraMap Γ(X, U) (Localization.Away d) r from eV.commutes r]
        simp only [IsLocalization.Away.map, IsLocalization.map_eq, toL, IsLocalization.Away.lift_eq,
          RingHom.comp_apply]
        have hr : e.hom (f.app U r) = algebraMap Γ(X, U) A' r := by
          rw [he, CommRingCat.comp_apply, Iso.inv_hom_id_apply]; rfl
        exact congrArg (algebraMap A' (Localization.Away d')) hr
      have hcomp_bij : Function.Bijective (eW.toRingHom.comp
          (IsLocalization.Away.map Γ(X, V) Γ(Y, Y.basicOpen (f.app U d)) (f.app U).hom d)) := by
        rw [hcomm]; exact hbij.comp eV.bijective
      exact (Function.Bijective.of_comp_iff' eW.bijective _).mp hcomp_bij
    haveI : IsIso (f.app V) := (ConcreteCategory.isIso_iff_bijective _).mpr hbijV
    haveI : IsIso (f ∣_ V) := by
      have heq : f ∣_ V = hW_aff.isoSpec.hom ≫ Spec.map (f.app V) ≫ hV_aff.isoSpec.inv := by
        rw [← cancel_mono hV_aff.isoSpec.hom, Category.assoc, Category.assoc,
          Iso.inv_hom_id, Category.comp_id]
        rw [← cancel_mono hV_aff.fromSpec]
        simp [IsAffineOpen.isoSpec_hom, morphismRestrict_ι]
      rw [heq]; infer_instance
    refine ⟨{
      source := f ⁻¹ᵁ V
      dense_source := hW_dense
      target := V
      dense_target := hV_dense
      iso := asIso (f ∣_ V)
    }, ?_⟩
    simp [Scheme.PartialIso.IsOver, morphismRestrict_ι]
  exact ⟨Y, f, hY_int, hf_proper, hf_smooth, hbir⟩

end OMA.CurveResolution

theorem OMA.solution :
    OMA.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R1.H2 := by
  intro k _ _ X sX _ _ _ _ hX
  exact OMA.CurveResolution.hasResolution_of_dim_one k sX hX
