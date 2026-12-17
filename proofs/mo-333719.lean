import OMAStatements.S_mo_333719
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric

-- Crux. For every universe u, let A = ULift.{u} GaussianInt,
-- G = Matrix.ProjectiveSpecialLinearGroup (Fin 2) A, and Q = ULift.{u} ℚ.
-- For all x y : groupHomology (Rep.trivial Q G Q) 3, x = y.
-- Equivalently, the third rational homology of PSL₂(ℤ[i]) is zero.

open CategoryTheory OMA.S_mo_333719

universe u

private abbrev triv (G : Type u) [Group G] := Rep.trivial (ULift.{u} ℤ) G (ULift.{u} ℤ)

private abbrev RankGL (R : Type u) [CommRing R] (n : ℕ) :=
  Matrix.GeneralLinearGroup (Fin n) R

private abbrev Gauss := ULift.{u} GaussianInt
private abbrev GaussFrac := FractionRing Gauss.{u}

private instance : IsDomain Gauss.{u} :=
  ULift.ringEquiv.injective.isDomain ULift.ringEquiv

private instance : IsPrincipalIdealRing Gauss.{u} :=
  IsPrincipalIdealRing.of_surjective ULift.ringEquiv.symm ULift.ringEquiv.symm.surjective

private instance : FiniteRingKrullDim Gauss.{u} := by
  rw [finiteRingKrullDim_iff_ne_bot_and_top]
  refine ⟨?_, ?_⟩
  · exact ne_bot_of_le_ne_bot (by simp : (0 : WithBot ℕ∞) ≠ ⊥)
      ringKrullDim_nonneg_of_nontrivial
  · exact ne_top_of_le_ne_top (by exact WithBot.coe_injective.ne (ENat.natCast_ne_top 1) : ((1 : ℕ) : WithBot ℕ∞) ≠ ⊤)
      (show ringKrullDim Gauss.{u} ≤ (1 : ℕ) from Ring.krullDimLE_iff.mp inferInstance)

private noncomputable abbrev rankThree (R : Type u) [CommRing R] (n : ℕ) :=
  integralHomology (Matrix.GeneralLinearGroup (Fin n) R) 3

private theorem integralHomologyMap_comp_apply {G H K : Type u} [Group G] [Group H] [Group K]
    (f : G →* H) (g : H →* K) (x : integralHomology G 3) :
    (integralHomologyMap (g.comp f) 3).hom x =
      (integralHomologyMap g 3).hom ((integralHomologyMap f 3).hom x) := by
  have h :
      integralHomologyMap (g.comp f) 3 =
        integralHomologyMap f 3 ≫ integralHomologyMap g 3 := by
    calc
      integralHomologyMap (g.comp f) 3 =
          groupHomology.map (A := triv G) (B := triv K) (g.comp f)
            ((𝟙 (triv G)) ≫ (Rep.resFunctor f).map (𝟙 (triv H))) 3 :=
        groupHomology.map_congr rfl rfl _
      _ = _ := groupHomology.map_comp (A := triv G) (B := triv H) (C := triv K)
        f g (𝟙 (triv G)) (𝟙 (triv H)) 3
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) x

private noncomputable def gaussComplex : Gauss.{u} →+* ULift.{u} ℂ :=
  ULift.ringEquiv.symm.toRingHom.comp (GaussianInt.toComplex.comp ULift.ringEquiv.toRingHom)

private theorem gaussComplex_injective : Function.Injective gaussComplex.{u} :=
  ULift.ringEquiv.symm.injective.comp (GaussianInt.toComplex_injective.comp ULift.ringEquiv.injective)

private noncomputable def gaussFracComplex : GaussFrac.{u} →+* ULift.{u} ℂ :=
  IsFractionRing.lift gaussComplex_injective

private instance : CharZero GaussFrac.{u} :=
  ⟨fun m n h => Nat.cast_injective (R := ℂ) (by
    have he := congrArg ULift.down (congrArg gaussFracComplex.{u} h)
    simpa only [map_natCast, ULift.down_natCast] using he)⟩

private theorem gaussFracComplex_comp :
    gaussFracComplex.{u}.comp (algebraMap Gauss.{u} GaussFrac.{u}) = gaussComplex.{u} := by
  apply RingHom.ext
  intro x
  exact IsFractionRing.lift_algebraMap (K := GaussFrac.{u}) gaussComplex_injective x

open scoped BigOperators

private noncomputable def cosetIndVector {G : Type u} [Group G] (S : Subgroup G)
    (q : G ⧸ S) : (Rep.ind S.subtype (triv S) : Rep (ULift.{u} ℤ) G) :=
  Representation.IndV.mk S.subtype (triv S).ρ q.out⁻¹ 1

private theorem cosetIndVector_mk {G : Type u} [Group G] (S : Subgroup G) (g : G) :
    cosetIndVector S (QuotientGroup.mk g) =
      Representation.IndV.mk S.subtype (triv S).ρ g⁻¹ 1 := by
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (s := S) g
  rw [cosetIndVector, hs, mul_inv_rev]
  let ρ := Representation.tprod
    ((Representation.leftRegular (ULift.{u} ℤ) G).comp S.subtype) (triv S).ρ
  have h := Representation.Coinvariants.mk_self_apply (ρ := ρ)
    s⁻¹ (MonoidAlgebra.of (ULift.{u} ℤ) G g⁻¹ ⊗ₜ[ULift.{u} ℤ] (1 : ULift.{u} ℤ))
  have he : ρ s⁻¹
      (MonoidAlgebra.of (ULift.{u} ℤ) G g⁻¹ ⊗ₜ[ULift.{u} ℤ] (1 : ULift.{u} ℤ)) =
    MonoidAlgebra.of (ULift.{u} ℤ) G ((s : G)⁻¹ * g⁻¹) ⊗ₜ[ULift.{u} ℤ] (1 : ULift.{u} ℤ) := by
    simp [ρ, Representation.leftRegular, Representation.trivial, Representation.tprod_apply,
      MonoidAlgebra.of_apply]
  rw [he] at h
  exact h

private theorem cosetIndVector_smul {G : Type u} [Group G] (S : Subgroup G)
    (g : G) (q : G ⧸ S) :
    (Rep.ind S.subtype (triv S)).ρ g (cosetIndVector S q) = cosetIndVector S (g • q) := by
  rw [← QuotientGroup.out_eq' q]
  change _ = cosetIndVector S (QuotientGroup.mk (g * q.out))
  rw [cosetIndVector_mk, cosetIndVector_mk]
  exact (Representation.ind_mk _ _ _ _ _).trans (by rw [mul_inv_rev])

private noncomputable def cosetSum {G : Type u} [Group G] (S : Subgroup G)
    [Fintype (G ⧸ S)] : triv G ⟶ Rep.ind S.subtype (triv S) :=
  Rep.ofHom ⟨LinearMap.toSpanSingleton (ULift.{u} ℤ)
      (Rep.ind S.subtype (triv S)) (∑ q : G ⧸ S, cosetIndVector S q),
    fun g => by
      apply LinearMap.ext
      intro a
      change a • (∑ q : G ⧸ S, cosetIndVector S q) =
        (Rep.ind S.subtype (triv S)).ρ g (a • ∑ q : G ⧸ S, cosetIndVector S q)
      rw [map_smul, map_sum]
      congr 1
      exact (Equiv.sum_comp (MulAction.toPerm g) (cosetIndVector S)).symm.trans
        (Finset.sum_congr rfl (fun q _ => (cosetIndVector_smul S g q).symm))⟩

private noncomputable def cosetAug {G : Type u} [Group G] (S : Subgroup G) :
    Rep.ind S.subtype (triv S) ⟶ triv G :=
  (Rep.indResHomEquiv S.subtype (triv S) (triv G)).symm (𝟙 (triv S))

private theorem cosetAug_apply {G : Type u} [Group G] (S : Subgroup G) (q : G ⧸ S) :
    (cosetAug S).hom (cosetIndVector S q) = 1 := by
  change ((Rep.indResHomEquiv S.subtype (triv S) (triv G)).symm (𝟙 (triv S))).hom
    (Representation.IndV.mk S.subtype (triv S).ρ q.out⁻¹ 1) = 1
  simp [Rep.indResHomEquiv, Representation.IndV.mk]
  rfl

private theorem cosetSum_comp {G : Type u} [Group G] (S : Subgroup G)
    [Fintype (G ⧸ S)] :
    cosetSum S ≫ cosetAug S = Fintype.card (G ⧸ S) • 𝟙 (triv G) := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  apply LinearMap.ext
  intro a
  change (cosetAug S).hom (a • ∑ q : G ⧸ S, cosetIndVector S q) = _
  rw [map_smul, map_sum, Finset.sum_congr rfl (fun q _ => cosetAug_apply S q)]
  simp only [Finset.sum_const, Finset.card_univ]
  change a * (Fintype.card (G ⧸ S) • (1 : ULift.{u} ℤ)) = Fintype.card (G ⧸ S) • a
  simp [nsmul_eq_mul, mul_comm]

private instance homologyChainsAdditive {k G : Type u} [CommRing k] [Group G] :
    (groupHomology.chainsFunctor k G).Additive where
  map_add := by
    intro A B f g
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro t a
    change (groupHomology.chainsMap (MonoidHom.id G) (f + g)).f n (Finsupp.single t a) =
      (groupHomology.chainsMap (MonoidHom.id G) f).f n (Finsupp.single t a) +
        (groupHomology.chainsMap (MonoidHom.id G) g).f n (Finsupp.single t a)
    rw [groupHomology.chainsMap_f_single, groupHomology.chainsMap_f_single,
      groupHomology.chainsMap_f_single]
    change Finsupp.single t (f.hom a + g.hom a) =
      Finsupp.single t (f.hom a) + Finsupp.single t (g.hom a)
    exact Finsupp.single_add t (f.hom a) (g.hom a)

private instance homologyAdditive {k G : Type u} [CommRing k] [Group G] (n : ℕ) :
    (groupHomology.functor k G n).Additive := by
  change (groupHomology.chainsFunctor k G ⋙
    HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.down ℕ) n).Additive
  infer_instance

private theorem torsion_of_finiteIndex {G : Type u} [Group G]
    (S : Subgroup G) [S.FiniteIndex] (n : ℕ)
    (h : ∀ x : integralHomology S n, ∃ m : ℕ, 0 < m ∧ m • x = 0)
    (x : integralHomology G n) : ∃ m : ℕ, 0 < m ∧ m • x = 0 := by
  classical
  letI : Fintype (G ⧸ S) := Fintype.ofFinite _
  let I := groupHomology.indIso S (triv S) n
  let T := groupHomology.functor (ULift.{u} ℤ) G n
  let a : groupHomology (Rep.ind S.subtype (triv S)) n :=
    (T.map (cosetSum S)).hom x
  obtain ⟨m, hm, hma⟩ := h (I.hom.hom a)
  have ha : m • a = 0 := (ModuleCat.mono_iff_injective I.hom).1 inferInstance
    (by
      change I.hom.hom (m • a) = I.hom.hom 0
      exact (map_nsmul I.hom.hom m a).trans hma |>.trans (map_zero I.hom.hom).symm)
  have hb : (T.map (cosetAug S)).hom a = Fintype.card (G ⧸ S) • x := by
    change ((T.map (cosetSum S) ≫ T.map (cosetAug S)).hom) x = _
    rw [← T.map_comp, cosetSum_comp, T.map_nsmul, T.map_id]
    rfl
  refine ⟨m * Fintype.card (G ⧸ S), Nat.mul_pos hm Fintype.card_pos, ?_⟩
  rw [mul_nsmul' x m (Fintype.card (G ⧸ S)), ← hb]
  exact (map_nsmul (T.map (cosetAug S)).hom m a).symm.trans
    ((congrArg (T.map (cosetAug S)).hom ha).trans (map_zero _))

private theorem coind_epi_of_finite_ker {k G H : Type u} [Field k] [CharZero k]
    [Group G] [Group H] (f : G →* H) (hf : Function.Surjective f) [Finite f.ker] :
    (Rep.coindFunctor.{u, u, u, u} k f).PreservesEpimorphisms where
  preserves {X Y} p := (Rep.epi_iff_surjective _).2 fun y => by
    classical
    letI : Fintype f.ker := Fintype.ofFinite _
    obtain ⟨v, hv⟩ := (Rep.epi_iff_surjective p).1 inferInstance (y.val 1)
    let c : k := Fintype.card f.ker
    have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    let a : X := c⁻¹ • ∑ s : f.ker, X.ρ s v
    have haar (s : f.ker) : X.ρ s a = a := by
      change X.ρ s.1 a = a
      simp only [a, map_smul, map_sum, ← Module.End.mul_apply, ← map_mul]
      congr 1
      exact Equiv.sum_comp (Equiv.mulLeft s) (fun r : f.ker => X.ρ r v)
    have hpa : p.hom a = y.val 1 := by
      have hy (s : f.ker) : Y.ρ s (y.val 1) = y.val 1 := by
        simpa only [MonoidHom.mem_ker.1 s.property, one_mul] using (y.property s 1).symm
      simp only [a, map_smul, map_sum, Rep.hom_comm_apply, hv, hy, Finset.sum_const,
        Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, ← smul_smul, inv_mul_cancel₀ hc, one_smul]
      change c⁻¹ • c • y.val 1 = y.val 1
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    choose σ hσ using hf
    let x : H → X := fun h => X.ρ (σ h) a
    refine ⟨⟨x, fun g h => ?_⟩, Subtype.ext (funext fun h => ?_)⟩
    · let s : f.ker := ⟨(σ (f g * h))⁻¹ * (g * σ h), by simp [hσ]⟩
      have hs : σ (f g * h) * s = g * σ h := by simp [s]
      simp only [x, ← Module.End.mul_apply, ← map_mul, ← hs]
      rw [map_mul, Module.End.mul_apply, haar]
    · change p.hom (X.ρ (σ h) a) = y.val h
      rw [Rep.hom_comm_apply, hpa, ← y.property (σ h) 1, hσ, mul_one]

private theorem ind_triv_mk_eq {k G H : Type u} [CommRing k] [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) (h : H) (a : k) :
    Representation.IndV.mk f (Rep.trivial k G k).ρ h a =
      Representation.IndV.mk f (Rep.trivial k G k).ρ 1 a := by
  obtain ⟨g, rfl⟩ := hf h
  have hh := Representation.Coinvariants.mk_self_apply
    (Representation.tprod ((Representation.leftRegular k H).comp f) (Rep.trivial k G k).ρ)
    g (MonoidAlgebra.single 1 (1 : k) ⊗ₜ[k] a)
  simpa [Representation.leftRegular, Representation.tprod_apply, Representation.IndV.mk,
    Rep.trivial_ρ, MonoidHom.comp_apply, LinearMap.comp_apply] using hh

private noncomputable def ind_triv_iso {k G H : Type u} [CommRing k] [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) :
    Rep.ind f (Rep.trivial k G k) ≅ Rep.trivial k H k where
  hom := (Rep.indResHomEquiv f (Rep.trivial k G k) (Rep.trivial k H k)).symm (𝟙 _)
  inv := Rep.ofHom ⟨Representation.IndV.mk f (Rep.trivial k G k).ρ 1, fun g => by
      apply LinearMap.ext
      intro a
      simp only [LinearMap.comp_apply, Rep.trivial_ρ, LinearMap.id_apply]
      change Representation.IndV.mk f (Rep.trivial k G k).ρ 1 a =
        (Rep.ind f (Rep.trivial k G k)).ρ g
          (Representation.IndV.mk f (Rep.trivial k G k).ρ 1 a)
      rw [Representation.ind_mk, one_mul, ind_triv_mk_eq f hf (g⁻¹) a]⟩
  hom_inv_id := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.toLinearMap_injective
    apply Representation.IndV.hom_ext
    intro h
    apply LinearMap.ext
    intro a
    change Representation.IndV.mk f (Rep.trivial k G k).ρ 1
      (((Rep.indResHomEquiv f (Rep.trivial k G k) (Rep.trivial k H k)).symm (𝟙 _)).hom
        (Representation.IndV.mk f (Rep.trivial k G k).ρ h a)) = _
    have he : ((Rep.indResHomEquiv f (Rep.trivial k G k) (Rep.trivial k H k)).symm
        (𝟙 _)).hom (Representation.IndV.mk f (Rep.trivial k G k).ρ h a) = a := by
      simp [Rep.indResHomEquiv, Representation.IndV.mk]
      rfl
    rw [he]
    exact (ind_triv_mk_eq f hf h a).symm
  inv_hom_id := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.toLinearMap_injective
    apply LinearMap.ext
    intro a
    change ((Rep.indResHomEquiv f (Rep.trivial k G k) (Rep.trivial k H k)).symm
        (𝟙 _)).hom (Representation.IndV.mk f (Rep.trivial k G k).ρ 1 a) = a
    simp [Rep.indResHomEquiv, Representation.IndV.mk]
    rfl

private noncomputable def homology_iso_of_finite_ker {k G H : Type u} [Field k]
    [CharZero k] [Group G] [Group H] (f : G →* H) (hf : Function.Surjective f)
    [Finite f.ker] (n : ℕ) :
    groupHomology (Rep.trivial k H k) n ≅ groupHomology (Rep.trivial k G k) n := by
  classical
  letI := coind_epi_of_finite_ker (k := k) f hf
  letI : (Rep.resFunctor (k := k) f).PreservesProjectiveObjects :=
    (Rep.resFunctor f).preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
      (Rep.resCoindAdjunction k f)
  let P := Rep.barResolution k H
  let Q := (Rep.resFunctor (k := k) f).mapProjectiveResolution P
  exact ((groupHomology.functor k H n).mapIso (ind_triv_iso (k := k) f hf)).symm ≪≫
    (groupHomologyIso _ n P) ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.down ℕ) n).mapIso
      ((NatIso.mapHomologicalComplex
        (Rep.coinvariantsTensorIndNatIso f (Rep.trivial k G k)) _).app P.complex) ≪≫
    (groupHomologyIso _ n Q).symm

private abbrev trivQ (G : Type u) [Group G] := Rep.trivial (ULift.{u} ℚ) G (ULift.{u} ℚ)

private def intToRat : ULift.{u} ℤ →+* ULift.{u} ℚ :=
  ULift.ringEquiv.symm.toRingHom.comp ((Int.castRingHom ℚ).comp ULift.ringEquiv.toRingHom)

private noncomputable def chainRat {T : Type u} : (T →₀ ULift.{u} ℤ) →+ (T →₀ ULift.{u} ℚ) :=
  Finsupp.mapRange.addMonoidHom intToRat.toAddMonoidHom

private theorem chainRat_injective {T : Type u} :
    Function.Injective (chainRat (T := T)) :=
  Finsupp.mapRange_injective _ (map_zero intToRat.toAddMonoidHom) (ULift.ringEquiv.symm.injective.comp
    (Int.cast_injective.comp ULift.ringEquiv.injective))

private theorem chainRat_d {G : Type u} [Group G] (n : ℕ)
    (a : (Fin (n + 1) → G) →₀ ULift.{u} ℤ) :
    chainRat (groupHomology.inhomogeneousChains.d (triv G) n a) =
      groupHomology.inhomogeneousChains.d (trivQ G) n (chainRat a) := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single t z =>
    have single_eq {T : Type u} (s : T) (v : ULift.{u} ℤ) :
        chainRat (Finsupp.single s v) = Finsupp.single s (intToRat v) :=
      Finsupp.mapRange_single (hf := map_zero intToRat.toAddMonoidHom)
    rw [groupHomology.inhomogeneousChains.d_single, single_eq,
      groupHomology.inhomogeneousChains.d_single]
    simp only [Rep.trivial_ρ_apply, map_add, map_sum, single_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finsupp.smul_single, single_eq]
    congr 1
    simp only [smul_eq_mul, map_mul, map_pow, map_neg, map_one]

private theorem chainRat_clear {T : Type u} (b : T →₀ ULift.{u} ℚ) :
    ∃ (m : ℕ) (a : T →₀ ULift.{u} ℤ), 0 < m ∧ chainRat a = m • b := by
  classical
  let m := ∏ t ∈ b.support, (b t).down.den
  let f : ULift.{u} ℚ → ULift.{u} ℤ := fun x => ULift.up
    (((m / x.down.den : ℕ) : ℤ) * x.down.num)
  have hf : f 0 = 0 := by
    apply ULift.ext
    simp [f]
  refine ⟨m, Finsupp.mapRange f hf b, Finset.prod_pos fun t _ => (b t).down.den_pos, ?_⟩
  apply Finsupp.ext
  intro t
  change (Finsupp.mapRange intToRat.toAddMonoidHom (map_zero _) (Finsupp.mapRange f hf b)) t =
    (m • b) t
  simp only [Finsupp.mapRange_apply, Finsupp.smul_apply]
  change intToRat (f (b t)) = m • b t
  by_cases ht : t ∈ b.support
  · have hd : (b t).down.den ∣ m := Finset.dvd_prod_of_mem _ ht
    apply ULift.ext
    let q := (b t).down
    change ((((m / q.den : ℕ) : ℤ) * q.num : ℤ) : ℚ) = m • q
    rw [Int.cast_mul, Int.cast_natCast, nsmul_eq_mul]
    have hmul : ((m / q.den : ℕ) : ℚ) * (q.den : ℚ) = m := by
      exact_mod_cast Nat.div_mul_cancel hd
    have hnum : (q.num : ℚ) = (q.den : ℚ) * q := by
      rw [mul_comm]
      exact (div_eq_iff (by exact_mod_cast q.den_ne_zero)).1 q.num_div_den
    rw [hnum, ← mul_assoc, hmul]
  · rw [Finsupp.notMem_support_iff.mp ht, hf, map_zero, smul_zero]

private theorem integral_torsion_of_rational_zero {G : Type u} [Group G]
    (h : Subsingleton (groupHomology (trivQ G) 3)) (x : integralHomology G 3) :
    ∃ m : ℕ, 0 < m ∧ m • x = 0 := by
  classical
  let P := groupHomology.inhomogeneousChains (triv G)
  let Q := groupHomology.inhomogeneousChains (trivQ G)
  have hex : Q.ExactAt 3 :=
    (Q.exactAt_iff_isZero_homology 3).2 (ModuleCat.isZero_iff_subsingleton.2 h)
  have hex' := (Q.exactAt_iff' 4 3 2 ((ComplexShape.down ℕ).prev_eq' rfl) (ChainComplex.next_nat_succ 2)).1 hex
  have pre := (ShortComplex.moduleCat_exact_iff _).1 hex'
  refine groupHomology_induction_on x fun c => ?_
  let v : (Fin 3 → G) →₀ ULift.{u} ℤ := (P.iCycles 3).hom c
  have hv : (P.d 3 2).hom v = 0 := by
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (P.iCycles_d 3 2)) c
  have hw : (Q.d 3 2).hom (chainRat v) = 0 := by
    change (Q.d (2 + 1) 2) (chainRat v) = 0
    rw [groupHomology.inhomogeneousChains.d_def, ← chainRat_d]
    change chainRat ((P.d 3 2).hom v) = 0
    rw [hv, map_zero]
  obtain ⟨b, hb⟩ := pre (chainRat v) hw
  change (Q.d 4 3).hom b = chainRat v at hb
  obtain ⟨m, a, hm, ha⟩ := chainRat_clear b
  have ha' : (P.d 4 3).hom a = m • v := by
    apply chainRat_injective
    change chainRat (groupHomology.inhomogeneousChains.d (triv G) 3 a) = _
    rw [chainRat_d, ha]
    change (Q.d 4 3).hom (m • b) = _
    rw [map_nsmul]
    exact (map_nsmul (Q.d 4 3).hom m b).trans (congrArg (m • ·) hb)
  have hc : (P.toCycles 4 3).hom a = m • c := by
    apply (ModuleCat.mono_iff_injective (P.iCycles 3)).1 inferInstance
    refine Eq.trans ?_ (map_nsmul (P.iCycles 3).hom m c).symm
    exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (P.toCycles_i (i := 4) (j := 3))) a).trans ha'
  refine ⟨m, hm, ?_⟩
  change m • (P.homologyπ 3).hom c = 0
  rw [← (map_nsmul (P.homologyπ 3).hom m c), ← hc]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (P.toCycles_comp_homologyπ 4 3)) a

private abbrev GaussSL := Matrix.SpecialLinearGroup (Fin 2) Gauss.{u}
private abbrev GaussPSL := Matrix.ProjectiveSpecialLinearGroup (Fin 2) Gauss.{u}
private abbrev GaussGL := Matrix.GeneralLinearGroup (Fin 2) Gauss.{u}
private abbrev gaussDet := Matrix.GeneralLinearGroup.det (n := Fin 2) (R := Gauss.{u})

private theorem gaussUnitsFinite : Finite (Gauss.{u})ˣ := by
  let a (x : (Gauss.{u})ˣ) : GaussianInt := (x : Gauss.{u}).down
  have hn (x : (Gauss.{u})ˣ) : (a x).re * (a x).re + (a x).im * (a x).im = 1 := by
    have hz : IsUnit (a x) :=
      x.isUnit.map (ULift.ringEquiv : Gauss.{u} ≃+* GaussianInt).toRingHom
    simpa [Zsqrtd.norm_def] using (Zsqrtd.norm_eq_one_iff' (by norm_num) (a x)).2 hz
  let f (x : (Gauss.{u})ˣ) : Set.Icc (-1 : ℤ) 1 × Set.Icc (-1 : ℤ) 1 :=
    (⟨(a x).re, by
      have h := hn x
      have hi := mul_self_nonneg (a x).im
      constructor <;> nlinarith⟩,
     ⟨(a x).im, by
      have h := hn x
      have hr := mul_self_nonneg (a x).re
      constructor <;> nlinarith⟩)
  refine Finite.of_injective f fun x y h => Units.ext ?_
  apply ULift.ext
  exact Zsqrtd.ext (congrArg (fun p => (p.1 : ℤ)) h) (congrArg (fun p => (p.2 : ℤ)) h)

private theorem gaussCenterFinite : Finite ↥(Subgroup.center GaussSL.{u}) := by
  letI := gaussUnitsFinite.{u}
  exact Finite.of_injective _ (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity
    (n := Fin 2) (R := Gauss.{u})).injective

private theorem gaussSL_range : Matrix.SpecialLinearGroup.toGL.range = gaussDet.{u}.ker := by
  ext g
  constructor
  · rintro ⟨s, rfl⟩
    exact Units.ext s.property
  · intro hg
    refine ⟨⟨(g : Matrix (Fin 2) (Fin 2) Gauss.{u}), ?_⟩, ?_⟩
    · exact congrArg Units.val (MonoidHom.mem_ker.1 hg)
    · exact Units.ext rfl

private noncomputable def gaussSLIso : GaussSL.{u} ≃* gaussDet.{u}.ker :=
  (MonoidHom.ofInjective Matrix.SpecialLinearGroup.toGL_injective).trans
    (MulEquiv.subgroupCongr gaussSL_range)

private theorem gaussRankTwoTorsion
    (h : Subsingleton (groupHomology (trivQ GaussPSL.{u}) 3))
    (x : rankThree Gauss.{u} 2) : ∃ m : ℕ, 0 < m ∧ m • x = 0 := by
  classical
  let f : GaussSL.{u} →* GaussPSL.{u} := QuotientGroup.mk' (Subgroup.center GaussSL.{u})
  letI : Finite f.ker := by
    change Finite (QuotientGroup.mk' (Subgroup.center GaussSL.{u})).ker
    rw [QuotientGroup.ker_mk']
    exact gaussCenterFinite
  letI : CharZero (ULift.{u} ℚ) :=
    ⟨fun _ _ hab => Nat.cast_injective (congrArg ULift.down hab)⟩
  let I := homology_iso_of_finite_ker (k := ULift.{u} ℚ) f
    (QuotientGroup.mk'_surjective _) 3
  letI := h
  have hSL : Subsingleton (groupHomology (trivQ GaussSL.{u}) 3) :=
    ((ModuleCat.mono_iff_injective I.inv).1 inferInstance).subsingleton
  letI := gaussUnitsFinite.{u}
  letI : gaussDet.{u}.ker.FiniteIndex := Subgroup.finiteIndex_ker _
  refine torsion_of_finiteIndex gaussDet.{u}.ker 3 (fun y => ?_) x
  let e := gaussSLIso.{u}
  let z := (integralHomologyMap e.symm.toMonoidHom 3).hom y
  obtain ⟨m, hm, hz⟩ := integral_torsion_of_rational_zero hSL z
  have hy : (integralHomologyMap e.toMonoidHom 3).hom z = y := by
    rw [← integralHomologyMap_comp_apply]
    have he : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id _ :=
      MonoidHom.ext e.apply_symm_apply
    rw [he]
    change (groupHomology.map (MonoidHom.id _) (𝟙 (triv _)) 3).hom y = y
    rw [groupHomology.map_id]
    rfl
  refine ⟨m, hm, ?_⟩
  rw [← hy, ← map_nsmul, hz, map_zero]


open CategoryTheory.Limits
open scoped BigOperators

namespace OctahedronBar

variable {G : Type u} [Group G]

abbrev coeff := ULift.{u} ℚ
abbrev triv (G : Type u) [Group G] := Rep.trivial coeff.{u} G coeff.{u}
abbrev Bar (G : Type u) (n : ℕ) := (Fin n → G) →₀ coeff.{u}

noncomputable abbrev d (n : ℕ) : Bar G (n+1) →ₗ[coeff.{u}] Bar G n :=
  (groupHomology.inhomogeneousChains.d (triv G) n).hom

noncomputable def edge (a b : G) : Bar G 1 :=
  Finsupp.single ![a⁻¹ * b] 1

noncomputable def triangle (a b c : G) : Bar G 2 :=
  Finsupp.single ![a⁻¹ * b, b⁻¹ * c] 1

noncomputable def tetra (a b c e : G) : Bar G 3 :=
  Finsupp.single ![a⁻¹ * b, b⁻¹ * c, c⁻¹ * e] 1

theorem d_triangle (a b c : G) : d 1 (triangle a b c) =
    edge b c - edge a c + edge a b := by
  classical
  rw [triangle, groupHomology.inhomogeneousChains.d_single]
  have h₀ : Fin.contractNth (0 : Fin 2) (· * ·) ![a⁻¹*b,b⁻¹*c] = ![a⁻¹*c] := by
    funext i
    fin_cases i
    change (a⁻¹ * b) * (b⁻¹ * c) = a⁻¹ * c
    group
  have h₁ : Fin.contractNth (1 : Fin 2) (· * ·) ![a⁻¹*b,b⁻¹*c] = ![a⁻¹*b] := by
    funext i
    fin_cases i
    rfl
  have h₂ : (fun i : Fin 1 => ![a⁻¹*b,b⁻¹*c] i.succ) = ![b⁻¹*c] := rfl
  rw [h₂]
  simp [Fin.sum_univ_succ, h₀, h₁, edge, sub_eq_add_neg, add_assoc]

theorem d_tetra (a b c e : G) : d 2 (tetra a b c e) =
    triangle b c e - triangle a c e + triangle a b e - triangle a b c := by
  classical
  rw [tetra, groupHomology.inhomogeneousChains.d_single]
  have h₀ : Fin.contractNth (0 : Fin 3) (· * ·) ![a⁻¹*b,b⁻¹*c,c⁻¹*e] = ![a⁻¹*c,c⁻¹*e] := by
    funext i
    fin_cases i
    · change (a⁻¹ * b) * (b⁻¹ * c) = a⁻¹ * c
      group
    · rfl
  have h₁ : Fin.contractNth (1 : Fin 3) (· * ·) ![a⁻¹*b,b⁻¹*c,c⁻¹*e] = ![a⁻¹*b,b⁻¹*e] := by
    funext i
    fin_cases i
    · rfl
    · change (b⁻¹ * c) * (c⁻¹ * e) = b⁻¹ * e
      group
  have h₂ : Fin.contractNth (2 : Fin 3) (· * ·) ![a⁻¹*b,b⁻¹*c,c⁻¹*e] = ![a⁻¹*b,b⁻¹*c] := by
    funext i
    fin_cases i <;> rfl
  have h₃ : (fun i : Fin 2 => ![a⁻¹*b,b⁻¹*c,c⁻¹*e] i.succ) = ![b⁻¹*c,c⁻¹*e] := rfl
  rw [h₃]
  simp [Fin.sum_univ_succ, h₀, h₁, h₂, triangle, sub_eq_add_neg, add_assoc]
  rw [show (-1 : coeff.{u}) ^ 3 = -1 by apply ULift.ext; norm_num]
  exact Finsupp.single_neg _ _

theorem triangle_translate (g a b c : G) :
    triangle (g*a) (g*b) (g*c) = triangle a b c := by
  unfold triangle
  simp [mul_assoc]

theorem tetra_translate (g a b c e : G) :
    tetra (g*a) (g*b) (g*c) (g*e) = tetra a b c e := by
  unfold tetra
  simp [mul_assoc]

noncomputable def antiTriangle (h a b : G) : Bar G 2 :=
  triangle h a b - triangle h b a

noncomputable def antiTetra (o h a b : G) : Bar G 3 :=
  tetra o h a b - tetra o h b a

theorem d_antiTetra (o h a b : G) : d 2 (antiTetra o h a b) =
    antiTriangle h a b - antiTriangle o a b + 2 • (triangle o h b - triangle o h a) := by
  simp only [antiTetra, antiTriangle, map_sub, d_tetra]
  abel

theorem eq_zero_of_eq_neg {n : ℕ} {z : Bar G n} (h : z = -z) : z = 0 := by
  ext t
  have ht := congrArg (fun f : Bar G n => (f t).down) h
  change (z t).down = - (z t).down at ht
  change (z t).down = 0
  linarith

section Distributions

variable {ι : Type*} [Fintype ι]

noncomputable def avgTriangle (h a b : ι → G) : Bar G 2 :=
  ∑ i, ∑ j, ∑ k, triangle (h i) (a j) (b k)

noncomputable def avgAntiTriangle (h a b : ι → G) : Bar G 2 :=
  avgTriangle h a b - avgTriangle h b a

noncomputable def avgAntiTetra (o : G) (h a b : ι → G) : Bar G 3 :=
  ∑ i, ∑ j, ∑ k, antiTetra o (h i) (a j) (b k)

noncomputable def avgConeEdge (o : G) (a b : ι → G) : Bar G 2 :=
  ∑ j, ∑ k, antiTriangle o (a j) (b k)

noncomputable def avgConeVertex (o : G) (h a : ι → G) : Bar G 2 :=
  ∑ i, ∑ j, triangle o (h i) (a j)

theorem d_avgAntiTetra (o : G) (h a b : ι → G) :
    d 2 (avgAntiTetra o h a b) =
      avgAntiTriangle h a b - Fintype.card ι • avgConeEdge o a b +
        (2 * Fintype.card ι) • (avgConeVertex o h b - avgConeVertex o h a) := by
  classical
  simp only [avgAntiTetra, map_sum, d_antiTetra, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, avgAntiTriangle,
    avgTriangle, avgConeEdge, avgConeVertex, ← Finset.smul_sum, mul_smul, smul_sub]
  have eq₁ : (∑ i, ∑ j, ∑ k, triangle (h i) (b k) (a j)) =
      ∑ i, ∑ j, ∑ k, triangle (h i) (b j) (a k) := by
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm
  simp only [antiTriangle, Finset.sum_sub_distrib, eq₁, Finset.smul_sum]
  rw [show (∑ j, ∑ k, triangle o (b k) (a j)) =
      ∑ j, ∑ k, triangle o (b j) (a k) from Finset.sum_comm]
  simp only [← mul_smul, Nat.mul_comm (Fintype.card ι) 2]

theorem avgTriangle_reindex (h a b : ι → G) (p q r : Equiv.Perm ι) :
    avgTriangle (h ∘ p) (a ∘ q) (b ∘ r) = avgTriangle h a b := by
  classical
  unfold avgTriangle
  calc
    _ = ∑ i, ∑ j, ∑ k, triangle (h (p i)) (a (q j)) (b k) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact Equiv.sum_comp r (fun k => triangle (h (p i)) (a (q j)) (b k))
    _ = ∑ i, ∑ j, ∑ k, triangle (h (p i)) (a j) (b k) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Equiv.sum_comp q (fun j => ∑ k, triangle (h (p i)) (a j) (b k))
    _ = _ := Equiv.sum_comp p (fun i => ∑ j, ∑ k, triangle (h i) (a j) (b k))

theorem avgTriangle_translate (g : G) (h a b : ι → G) :
    avgTriangle (fun j => g * h j) (fun j => g * a j) (fun j => g * b j) =
      avgTriangle h a b := by
  simp only [avgTriangle, triangle_translate]

theorem avgAntiTriangle_swap (h a b : ι → G) :
    avgAntiTriangle h b a = -avgAntiTriangle h a b := by
  unfold avgAntiTriangle
  abel

theorem avgConeEdge_swap (o : G) (a b : ι → G) :
    avgConeEdge o b a = -avgConeEdge o a b := by
  classical
  unfold avgConeEdge
  rw [Finset.sum_comm]
  simp only [antiTriangle, ← Finset.sum_neg_distrib, neg_sub]

variable {κ : Type*} [Fintype κ]

noncomputable def polygon (h : ι → G) (v : κ → ι → G) (next : Equiv.Perm κ) : Bar G 2 :=
  ∑ j, avgAntiTriangle h (v j) (v (next j))

noncomputable def conePolygon (o : G) (h : ι → G) (v : κ → ι → G)
    (next : Equiv.Perm κ) : Bar G 3 :=
  ∑ j, avgAntiTetra o h (v j) (v (next j))

theorem d_conePolygon (o : G) (h : ι → G) (v : κ → ι → G) (next : Equiv.Perm κ) :
    d 2 (conePolygon o h v next) =
      polygon h v next - Fintype.card ι • ∑ j, avgConeEdge o (v j) (v (next j)) := by
  classical
  simp only [conePolygon, polygon, map_sum, d_avgAntiTetra, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.smul_sum]
  rw [Equiv.sum_comp next (fun j => avgConeVertex o h (v j)), sub_self, smul_zero, add_zero]

theorem polygon_reflection (h : ι → G) (v : κ → ι → G) (next rev : Equiv.Perm κ)
    (g : G) (ph : Equiv.Perm ι) (pv : κ → Equiv.Perm ι)
    (hh : ∀ i, g * h i = h (ph i))
    (hv : ∀ j i, g * v j i = v (rev j) (pv j i))
    (hr : ∀ j, next (rev (next j)) = rev j) :
    polygon h v next = 0 := by
  classical
  have ht (j k : κ) :
      avgTriangle h (v j) (v k) = avgTriangle h (v (rev j)) (v (rev k)) := by
    rw [← avgTriangle_translate g h (v j) (v k)]
    simp_rw [hh, hv]
    exact avgTriangle_reindex h (v (rev j)) (v (rev k)) ph (pv j) (pv k)
  have hneg : polygon h v next = -polygon h v next := by
    unfold polygon
    calc
      _ = ∑ j, avgAntiTriangle h (v (rev j)) (v (rev (next j))) := by
        apply Finset.sum_congr rfl
        intro j _
        unfold avgAntiTriangle
        rw [ht j (next j), ht (next j) j]
      _ = ∑ j, -(avgAntiTriangle h (v (rev (next j))) (v (next (rev (next j))))) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hr j, avgAntiTriangle_swap h (v (rev (next j))) (v (rev j))]
      _ = _ := by
        rw [← Finset.sum_neg_distrib]
        exact Equiv.sum_comp (next.trans rev) (fun j => -avgAntiTriangle h (v j) (v (next j)))
  exact eq_zero_of_eq_neg hneg

theorem pairedEdges_zero (o : G) (a b : κ → ι → G) (opp : Equiv.Perm κ)
    (ho : ∀ j, a (opp j) = b j ∧ b (opp j) = a j) :
    ∑ j, avgConeEdge o (a j) (b j) = 0 := by
  classical
  apply eq_zero_of_eq_neg
  calc
    _ = ∑ j, avgConeEdge o (a (opp j)) (b (opp j)) :=
      (Equiv.sum_comp opp (fun j => avgConeEdge o (a j) (b j))).symm
    _ = ∑ j, -avgConeEdge o (a j) (b j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [(ho j).1, (ho j).2, avgConeEdge_swap]
    _ = _ := Finset.sum_neg_distrib (fun j => avgConeEdge o (a j) (b j))

end Distributions

end OctahedronBar


namespace OctahedronFaces

abbrev Vertex := Fin 6
abbrev TruncatedVertex := Vertex × Vertex

def hexagon : Fin 8 → Fin 6 → TruncatedVertex :=
  ![![(0, 2), (2, 0), (2, 3), (3, 2), (3, 0), (0, 3)], ![(0, 3), (3, 0), (3, 5), (5, 3), (5, 0), (0, 5)], ![(0, 5), (5, 0), (5, 4), (4, 5), (4, 0), (0, 4)], ![(0, 4), (4, 0), (4, 2), (2, 4), (2, 0), (0, 2)], ![(1, 3), (3, 1), (3, 2), (2, 3), (2, 1), (1, 2)], ![(1, 5), (5, 1), (5, 3), (3, 5), (3, 1), (1, 3)], ![(1, 4), (4, 1), (4, 5), (5, 4), (5, 1), (1, 5)], ![(1, 2), (2, 1), (2, 4), (4, 2), (4, 1), (1, 4)]]

def cusp : Fin 6 → Fin 4 → TruncatedVertex :=
  ![![(0, 2), (0, 3), (0, 5), (0, 4)], ![(1, 3), (1, 2), (1, 4), (1, 5)], ![(2, 3), (2, 0), (2, 4), (2, 1)], ![(3, 0), (3, 2), (3, 1), (3, 5)], ![(4, 0), (4, 5), (4, 1), (4, 2)], ![(5, 0), (5, 3), (5, 1), (5, 4)]]

def edgeAt (j : Fin 72) : TruncatedVertex × TruncatedVertex :=
  match finSumFinEquiv.symm j with
  | Sum.inl (k : Fin 48) =>
    let (f,t) := (finProdFinEquiv : Fin 8 × Fin 6 ≃ Fin 48).symm k
    (hexagon f t, hexagon f (t + 1))
  | Sum.inr (k : Fin 24) =>
    let (f,t) := (finProdFinEquiv : Fin 6 × Fin 4 ≃ Fin 24).symm k
    (cusp f t, cusp f (t + 1))

def oppositeIndex : Fin 72 → Fin 72 :=
  ![22, 56, 26, 60, 6, 48, 4, 63, 32, 68, 12, 49, 10, 71, 38, 64, 18, 50, 16, 67, 44, 57, 0, 51, 34, 61, 2, 59, 42, 52, 40, 69, 8, 62, 24, 55, 46, 65, 14, 70, 30, 54, 28, 58, 20, 66, 36, 53, 5, 11, 17, 23, 29, 47, 41, 35, 1, 21, 43, 27, 3, 25, 33, 7, 15, 37, 45, 19, 9, 31, 39, 13]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem oppositeIndex_involutive : Function.Involutive oppositeIndex := by
  change ∀ i : Fin 72, oppositeIndex (oppositeIndex i) = i
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem oppositeIndex_edgeAt (j : Fin 72) :
    edgeAt (oppositeIndex j) = (edgeAt j).swap := by
  revert j
  decide

def opposite : Equiv.Perm (Fin 72) :=
  ⟨oppositeIndex, oppositeIndex, oppositeIndex_involutive, oppositeIndex_involutive⟩

theorem cusp_first (j : Fin 6) (i : Fin 4) : (cusp j i).1 = j := by
  revert j i
  decide

open scoped Matrix

abbrev Mat := Matrix (Fin 2) (Fin 2) GaussianInt

def representative : Vertex → Fin 2 → GaussianInt :=
  ![
    ![⟨1, 0⟩, ⟨0, 0⟩],
    ![⟨1, 0⟩, ⟨1, -1⟩],
    ![⟨0, 0⟩, ⟨1, 0⟩],
    ![⟨1, 0⟩, ⟨1, 0⟩],
    ![⟨0, 1⟩, ⟨1, 0⟩],
    ![⟨1, 1⟩, ⟨1, 0⟩]]

def basisMatrix (e : TruncatedVertex) : Mat :=
  Matrix.of fun i j => if j = 0 then representative e.1 i else representative e.2 i

def gaussianUnit : Fin 4 → GaussianInt :=
  ![⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩]

def faceReflection : Fin 8 → Mat :=
  ![
    !![⟨-1, 0⟩, ⟨1, 0⟩; ⟨0, 0⟩, ⟨1, 0⟩],
    !![⟨-1, 0⟩, ⟨2, 1⟩; ⟨0, 0⟩, ⟨1, 0⟩],
    !![⟨-1, 0⟩, ⟨1, 2⟩; ⟨0, 0⟩, ⟨1, 0⟩],
    !![⟨-1, 0⟩, ⟨0, 1⟩; ⟨0, 0⟩, ⟨1, 0⟩],
    !![⟨0, 1⟩, ⟨0, -1⟩; ⟨0, 2⟩, ⟨0, -1⟩],
    !![⟨2, 1⟩, ⟨-1, -2⟩; ⟨2, 0⟩, ⟨-2, -1⟩],
    !![⟨2, -1⟩, ⟨-2, -1⟩; ⟨0, -2⟩, ⟨-2, 1⟩],
    !![⟨0, -1⟩, ⟨-1, 0⟩; ⟨-2, 0⟩, ⟨0, 1⟩]]

def faceReverse : Equiv.Perm (Fin 6) :=
  ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩

def faceShift : Fin 8 → Fin 6 → Fin 4 × Fin 4 :=
  ![
    ![(2, 0), (0, 2), (0, 0), (0, 0), (0, 2), (2, 0)],
    ![(2, 0), (0, 2), (0, 0), (0, 0), (0, 2), (2, 0)],
    ![(2, 0), (0, 2), (0, 0), (0, 0), (0, 2), (2, 0)],
    ![(2, 0), (0, 2), (0, 0), (0, 0), (0, 2), (2, 0)],
    ![(2, 1), (1, 2), (1, 3), (3, 1), (3, 2), (2, 3)],
    ![(2, 1), (1, 2), (1, 3), (3, 1), (3, 2), (2, 3)],
    ![(2, 1), (1, 2), (1, 3), (3, 1), (3, 2), (2, 3)],
    ![(2, 1), (1, 2), (1, 3), (3, 1), (3, 2), (2, 3)]]

def diagonalUnit (j : Fin 4 × Fin 4) : Mat :=
  Matrix.diagonal ![gaussianUnit j.1, gaussianUnit j.2]

set_option maxRecDepth 4096 in
theorem gaussianUnit_mul (a b : Fin 4) :
    gaussianUnit (a + b) = gaussianUnit a * gaussianUnit b := by
  revert a b
  decide

set_option maxRecDepth 4096 in
theorem gaussianUnit_norm (a : Fin 4) : (gaussianUnit a).norm = 1 := by
  revert a
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem hexagon_det (f : Fin 8) (j : Fin 6) : (basisMatrix (hexagon f j)).det.norm = 1 := by
  revert f j
  simp only [Matrix.det_fin_two]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem cusp_det (f : Fin 6) (j : Fin 4) : (basisMatrix (cusp f j)).det.norm = 1 := by
  revert f j
  simp only [Matrix.det_fin_two]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem faceReflection_sq (f : Fin 8) : faceReflection f * faceReflection f = 1 := by
  apply Matrix.ext
  intro i j
  apply Zsqrtd.ext <;> revert f i j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two] <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem faceReflection_basis (f : Fin 8) (j : Fin 6) :
    faceReflection f * basisMatrix (hexagon f j) =
      basisMatrix (hexagon f (faceReverse j)) * diagonalUnit (faceShift f j) := by
  apply Matrix.ext
  intro i k
  revert f j i k
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  decide

theorem faceReverse_next (j : Fin 6) : faceReverse (j + 1) + 1 = faceReverse j := by
  revert j
  decide

end OctahedronFaces


namespace OctahedronFaces

open OctahedronBar
open scoped Matrix BigOperators

abbrev GaussianGL := Matrix.GeneralLinearGroup (Fin 2) GaussianInt
abbrev DiagonalIndex := Fin 4 × Fin 4
abbrev DistIndex := Bool × DiagonalIndex

noncomputable def edgeBasis (e : TruncatedVertex) : GaussianGL :=
  if h : (basisMatrix e).det.norm = 1 then
    Matrix.GeneralLinearGroup.mk'' _ ((Zsqrtd.norm_eq_one_iff' (by norm_num) _).1 h)
  else 1

noncomputable def diagonalGroup (j : DiagonalIndex) : GaussianGL :=
  Matrix.GeneralLinearGroup.mk'' (diagonalUnit j) (by
    apply (Zsqrtd.norm_eq_one_iff' (by norm_num) _).1
    simp [diagonalUnit, Matrix.det_diagonal, Fin.prod_univ_two, Zsqrtd.norm_mul, gaussianUnit_norm])

noncomputable def reflectionGroup (f : Fin 8) : GaussianGL :=
  ⟨faceReflection f, faceReflection f, faceReflection_sq f, faceReflection_sq f⟩

theorem edgeBasis_val (e : TruncatedVertex) (h : (basisMatrix e).det.norm = 1) :
    (edgeBasis e).val = basisMatrix e := by
  unfold edgeBasis
  rw [dif_pos h]
  rfl

theorem diagonalGroup_val (j : DiagonalIndex) : (diagonalGroup j).val = diagonalUnit j := rfl

theorem diagonalUnit_add (p q : DiagonalIndex) :
    diagonalUnit (p + q) = diagonalUnit p * diagonalUnit q := by
  unfold diagonalUnit
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext t
  fin_cases t <;> exact gaussianUnit_mul _ _

noncomputable def edgeDist (e : TruncatedVertex) (i : DistIndex) : GaussianGL :=
  edgeBasis e * diagonalGroup i.2

def anchorIndex (b : Bool) : Fin 6 := if b then 5 else 0

noncomputable def hexAnchor (f : Fin 8) (i : DistIndex) : GaussianGL :=
  edgeDist (hexagon f (anchorIndex i.1)) i

noncomputable def cuspAnchor (f : Fin 6) : DistIndex → GaussianGL :=
  edgeDist (cusp f 0)

def hexPerm (f : Fin 8) (j : Fin 6) : Equiv.Perm DistIndex :=
  (Equiv.refl Bool).prodCongr (Equiv.addLeft (faceShift f j))

def anchorPerm (f : Fin 8) : Equiv.Perm DistIndex where
  toFun i := (!i.1, faceShift f (anchorIndex i.1) + i.2)
  invFun i := (!i.1, i.2 - faceShift f (anchorIndex (!i.1)))
  left_inv i := by
    rcases i with ⟨b, p⟩
    simp [add_comm]
  right_inv i := by
    rcases i with ⟨b, p⟩
    simp [add_comm]

theorem reflection_edgeDist (f : Fin 8) (j : Fin 6) (i : DistIndex) :
    reflectionGroup f * edgeDist (hexagon f j) i =
      edgeDist (hexagon f (faceReverse j)) (hexPerm f j i) := by
  apply Units.ext
  simp only [edgeDist, Units.val_mul, edgeBasis_val _ (hexagon_det f j),
    edgeBasis_val _ (hexagon_det f (faceReverse j)), diagonalGroup_val]
  change faceReflection f * (basisMatrix (hexagon f j) * diagonalUnit i.2) =
    basisMatrix (hexagon f (faceReverse j)) * diagonalUnit (faceShift f j + i.2)
  rw [← mul_assoc, faceReflection_basis, mul_assoc, diagonalUnit_add]

theorem anchorIndex_flip (b : Bool) : anchorIndex (!b) = faceReverse (anchorIndex b) := by
  revert b
  decide

theorem reflection_anchor (f : Fin 8) (i : DistIndex) :
    reflectionGroup f * hexAnchor f i = hexAnchor f (anchorPerm f i) := by
  unfold hexAnchor
  rw [reflection_edgeDist]
  unfold edgeDist
  change edgeBasis (hexagon f (faceReverse (anchorIndex i.1))) *
      diagonalGroup (faceShift f (anchorIndex i.1) + i.2) =
    edgeBasis (hexagon f (anchorIndex (!i.1))) *
      diagonalGroup (faceShift f (anchorIndex i.1) + i.2)
  rw [anchorIndex_flip]

theorem hexagon_bar_zero (f : Fin 8) :
    polygon (hexAnchor f) (fun j => edgeDist (hexagon f j)) (Equiv.addRight 1) = 0 :=
  polygon_reflection _ _ _ faceReverse (reflectionGroup f) (anchorPerm f)
    (hexPerm f) (reflection_anchor f) (reflection_edgeDist f) faceReverse_next

theorem sum_surface_edges {M : Type*} [AddCommMonoid M]
    (f : TruncatedVertex → TruncatedVertex → M) :
    (∑ j : Fin 72, f (edgeAt j).1 (edgeAt j).2) =
      (∑ j : Fin 8, ∑ k : Fin 6, f (hexagon j k) (hexagon j (k + 1))) +
      (∑ j : Fin 6, ∑ k : Fin 4, f (cusp j k) (cusp j (k + 1))) := by
  classical
  let e : Sum (Fin 8 × Fin 6) (Fin 6 × Fin 4) ≃ Fin 72 :=
    (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv
  rw [← Equiv.sum_comp e (fun j => f (edgeAt j).1 (edgeAt j).2), Fintype.sum_sum_type]
  simp only [e, edgeAt, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
    Sum.map_inl, Sum.map_inr]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]

noncomputable def barCone : Bar GaussianGL 3 :=
  (∑ j : Fin 8,
    conePolygon 1 (hexAnchor j) (fun k => edgeDist (hexagon j k)) (Equiv.addRight 1)) +
  (∑ j : Fin 6,
    conePolygon 1 (cuspAnchor j) (fun k => edgeDist (cusp j k)) (Equiv.addRight 1))

noncomputable def cuspSurface : Bar GaussianGL 2 :=
  ∑ j : Fin 6, polygon (cuspAnchor j) (fun k => edgeDist (cusp j k)) (Equiv.addRight 1)

theorem octahedron_boundary : d 2 barCone = cuspSurface := by
  classical
  have hcancel := pairedEdges_zero (1 : GaussianGL)
    (fun j => edgeDist (edgeAt j).1) (fun j => edgeDist (edgeAt j).2)
    opposite (fun j => by
      have h := oppositeIndex_edgeAt j
      change edgeDist (edgeAt (oppositeIndex j)).1 = edgeDist (edgeAt j).2 ∧
        edgeDist (edgeAt (oppositeIndex j)).2 = edgeDist (edgeAt j).1
      rw [h]
      exact ⟨rfl, rfl⟩)
  rw [sum_surface_edges (fun a b => avgConeEdge 1 (edgeDist a) (edgeDist b))] at hcancel
  simp only [barCone, cuspSurface, map_add, map_sum, d_conePolygon, hexagon_bar_zero,
    zero_sub, Finset.sum_neg_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum]
  let X := ∑ j : Fin 8, ∑ k : Fin 6,
    avgConeEdge 1 (edgeDist (hexagon j k)) (edgeDist (hexagon j (k + 1)))
  let Y := ∑ j : Fin 6, ∑ k : Fin 4,
    avgConeEdge 1 (edgeDist (cusp j k)) (edgeDist (cusp j (k + 1)))
  let P := ∑ j : Fin 6, polygon (cuspAnchor j) (fun k => edgeDist (cusp j k)) (Equiv.addRight 1)
  change X + Y = 0 at hcancel
  change -(Fintype.card DistIndex • X) + (P - Fintype.card DistIndex • Y) = P
  rw [add_eq_zero_iff_eq_neg.mp hcancel, smul_neg, neg_neg]
  abel

def cuspInverse : Fin 6 → Mat :=
  ![
    !![⟨1, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨1, 0⟩],
    !![⟨0, -1⟩, ⟨0, 1⟩; ⟨1, 1⟩, ⟨0, -1⟩],
    !![⟨-1, 0⟩, ⟨1, 0⟩; ⟨1, 0⟩, ⟨0, 0⟩],
    !![⟨0, 0⟩, ⟨1, 0⟩; ⟨1, 0⟩, ⟨-1, 0⟩],
    !![⟨0, 0⟩, ⟨1, 0⟩; ⟨1, 0⟩, ⟨0, -1⟩],
    !![⟨0, 0⟩, ⟨1, 0⟩; ⟨1, 0⟩, ⟨-1, -1⟩]]

set_option maxRecDepth 4096 in
theorem cuspInverse_mul (f : Fin 6) :
    cuspInverse f * basisMatrix (cusp f 0) = 1 := by
  apply Matrix.ext
  intro i j
  apply Zsqrtd.ext <;> revert f i j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two] <;> decide

set_option maxRecDepth 4096 in
theorem cuspInverse_lower (f : Fin 6) (j : Fin 4) :
    (cuspInverse f * basisMatrix (cusp f j)) 1 0 = 0 := by
  revert f j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  decide

theorem cuspBasis_inv (f : Fin 6) : (edgeBasis (cusp f 0))⁻¹.val = cuspInverse f := by
  let g := edgeBasis (cusp f 0)
  change g⁻¹.val = cuspInverse f
  have h : cuspInverse f * g.val = 1 := by
    dsimp only [g]
    rw [edgeBasis_val _ (cusp_det _ _)]
    exact cuspInverse_mul f
  calc
    _ = (cuspInverse f * g.val) * g⁻¹.val := by rw [h, one_mul]
    _ = _ := by rw [mul_assoc, g.mul_inv, mul_one]

theorem cuspTranslated_lower (f : Fin 6) (j : Fin 4) (i : DistIndex) :
    (((edgeBasis (cusp f 0))⁻¹ * edgeDist (cusp f j) i).val) 1 0 = 0 := by
  simp only [edgeDist, Units.val_mul, edgeBasis_val _ (cusp_det f j), cuspBasis_inv, diagonalGroup_val]
  rw [← mul_assoc, diagonalUnit, Matrix.mul_diagonal, cuspInverse_lower, zero_mul]

def upper : Subgroup GaussianGL where
  carrier := {g | g.val 1 0 = 0}
  one_mem' := by change (1 : Mat) 1 0 = 0; decide
  mul_mem' {g h} hg hh := by
    change g.val 1 0 = 0 at hg
    change h.val 1 0 = 0 at hh
    change (g.val * h.val) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hg, hh]
  inv_mem' {g} hg := by
    change g.val 1 0 = 0 at hg
    change g⁻¹.val 1 0 = 0
    have hdet := Matrix.GeneralLinearGroup.det_ne_zero g
    rw [Matrix.det_fin_two, hg, mul_zero, sub_zero] at hdet
    have hii : g.val 1 1 ≠ 0 := fun h => hdet (by rw [h, mul_zero])
    have h := congrArg (fun m : Mat => m 1 0) g.mul_inv
    have hz : (1 : Mat) 1 0 = 0 := by decide
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hg, zero_mul, zero_add, hz] at h
    exact (mul_eq_zero.mp h).resolve_left hii

noncomputable def cuspLift (f : Fin 6) (j : Fin 4) (i : DistIndex) : upper :=
  ⟨(edgeBasis (cusp f 0))⁻¹ * edgeDist (cusp f j) i, cuspTranslated_lower f j i⟩

noncomputable def upperCuspSurface : Bar upper 2 :=
  ∑ j : Fin 6, polygon (cuspLift j 0) (cuspLift j) (Equiv.addRight 1)

theorem includeUpper_triangle (a b c : upper) :
    Finsupp.mapDomain (fun t : Fin 2 → upper => upper.subtype ∘ t) (triangle a b c) =
      triangle (a : GaussianGL) (b : GaussianGL) (c : GaussianGL) := by
  rw [triangle, Finsupp.mapDomain_single]
  congr 1
  funext i
  fin_cases i <;> rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem includeUpper_cuspSurface :
    Finsupp.mapDomain (fun t : Fin 2 → upper => upper.subtype ∘ t) upperCuspSurface =
      cuspSurface := by
  classical
  let m : Bar upper 2 →+ Bar GaussianGL 2 := Finsupp.mapDomain.addMonoidHom (fun t : Fin 2 → upper => upper.subtype ∘ t)
  change m upperCuspSurface = cuspSurface
  simp only [upperCuspSurface, cuspSurface, polygon, avgAntiTriangle, avgTriangle, map_sum, map_sub]
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro j _
  refine congrArg₂ (· - ·) ?_ ?_
  all_goals
    apply Finset.sum_congr rfl
    intro h _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    refine (includeUpper_triangle _ _ _).trans ?_
    exact triangle_translate _ _ _ _

theorem upperCuspSurface_cycle : d 1 upperCuspSurface = 0 := by
  let P := groupHomology.inhomogeneousChains (OctahedronBar.triv upper)
  let Q := groupHomology.inhomogeneousChains (OctahedronBar.triv GaussianGL)
  let m : P ⟶ Q := groupHomology.chainsMap upper.subtype (𝟙 _)
  have hm (n : ℕ) (c : Bar upper n) :
      m.f n c = Finsupp.mapDomain (fun t => upper.subtype ∘ t) c := by
    change Finsupp.mapRange id rfl (Finsupp.mapDomain (fun t => upper.subtype ∘ t) c) = _
    rw [Finsupp.mapRange_id]
  have hi : Function.Injective (m.f 1).hom := by
    intro x y h
    change m.f 1 x = m.f 1 y at h
    rw [hm, hm] at h
    exact Finsupp.mapDomain_injective Subtype.coe_injective.comp_left h
  have hc : m.f 2 upperCuspSurface = cuspSurface := (hm _ _).trans includeUpper_cuspSurface
  apply hi
  change m.f 1 (d 1 upperCuspSurface) = m.f 1 0
  rw [map_zero]
  have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (m.comm 2 1)) upperCuspSurface
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  change (Q.d 2 1).hom (m.f 2 upperCuspSurface) = (m.f 1).hom ((P.d 2 1).hom upperCuspSurface) at h
  rw [groupHomology.inhomogeneousChains.d_def, groupHomology.inhomogeneousChains.d_def, hc] at h
  change d 1 cuspSurface = m.f 1 (d 1 upperCuspSurface) at h
  rw [← h, ← octahedron_boundary]
  have hzero := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (Q.d_comp_d 3 2 1)) barCone
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at hzero
  change (Q.d 2 1).hom ((Q.d 3 2).hom barCone) = 0 at hzero
  rw [groupHomology.inhomogeneousChains.d_def, groupHomology.inhomogeneousChains.d_def] at hzero
  exact hzero

def projectiveDet (a b : Vertex) : GaussianInt :=
  representative a 0 * representative b 1 - representative a 1 * representative b 0

def crossNum (a b c d : Vertex) : GaussianInt := projectiveDet a c * projectiveDet b d

def crossDen (a b c d : Vertex) : GaussianInt := projectiveDet a d * projectiveDet b c

def allDistinct (a b c d : Vertex) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

instance (a b c d : Vertex) : Decidable (allDistinct a b c d) := by
  unfold allDistinct
  infer_instance

def shapeSign (a b c d : Vertex) : ℤ :=
  if allDistinct a b c d then
    if 0 < ((crossNum a b c d) * star (crossDen a b c d)).im then 1 else -1
  else 0

def shapeOrbit (a b c d : Vertex) : Prop :=
  let N := crossNum a b c d
  let D := crossDen a b c d
  D ≠ 0 ∧ (N = (⟨0, 1⟩ : GaussianInt) * D ∨ N = (⟨0, -1⟩ : GaussianInt) * D ∨
    N = (⟨1, 1⟩ : GaussianInt) * D ∨ N = (⟨1, -1⟩ : GaussianInt) * D ∨
    2 * N = (⟨1, 1⟩ : GaussianInt) * D ∨ 2 * N = (⟨1, -1⟩ : GaussianInt) * D)

instance (a b c d : Vertex) : Decidable (shapeOrbit a b c d) := by
  unfold shapeOrbit
  infer_instance

def idealTriangleCoefficient (a b c d : Vertex) : ℤ :=
  shapeSign a b c d - shapeSign a b d c

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem hexagon_shapeOrbit (f : Fin 8) (j : Fin 6) (swapped : Bool) :
    let a := (hexagon f (0 : Fin 6)).1
    let b := (hexagon f (if swapped then j + 1 else j)).1
    let c := (hexagon f (if swapped then j else j + 1)).1
    allDistinct 0 a b c → shapeOrbit 0 a b c := by
  revert f j swapped
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem normalized_volume_coefficient :
    (∑ f : Fin 8, ∑ j : Fin 6,
      idealTriangleCoefficient 0 (hexagon f 0).1 (hexagon f j).1 (hexagon f (j + 1)).1) = -8 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  decide

end OctahedronFaces


namespace OctahedronBar

variable {G : Type u} [Group G]

noncomputable def pair (a b : G) : Bar G 2 := triangle 1 a (a * b)

noncomputable def triple (a b c : G) : Bar G 3 := tetra 1 a (a * b) (a * b * c)

theorem d_triple (a b c : G) :
    d 2 (triple a b c) = pair b c - pair (a * b) c + pair a (b * c) - pair a b := by
  rw [triple, d_tetra]
  unfold pair
  have ht : triangle a (a * b) (a * b * c) = triangle 1 b (b * c) := by
    simpa only [mul_one, mul_assoc] using triangle_translate a 1 b (b * c)
  rw [ht, mul_assoc a b c]

noncomputable def commutingPair (a c : G) : Bar G 2 := pair a c - pair c a

noncomputable def shuffle (a b c : G) : Bar G 3 :=
  triple a b c - triple a c b + triple c a b

theorem d_shuffle (a b c : G) (hac : Commute a c) (hbc : Commute b c) :
    d 2 (shuffle a b c) =
      commutingPair b c - commutingPair (a * b) c + commutingPair a c := by
  simp only [shuffle, map_add, map_sub, d_triple, commutingPair, hac.eq, hbc.eq]
  abel

theorem d_fill_commutator (a b q c : G) (hq : a * b = q * (b * a))
    (ha : Commute a c) (hb : Commute b c) (hc : Commute q c) :
    d 2 (shuffle b a c + shuffle q (b * a) c - shuffle a b c) = commutingPair q c := by
  simp only [map_add, map_sub, d_shuffle b a c hb ha, d_shuffle a b c ha hb,
    d_shuffle q (b * a) c hc (hb.mul_left ha), ← hq]
  abel

noncomputable def prismEdge (s a b : G) : Bar G 2 :=
  triangle a (a * s⁻¹) (b * s⁻¹) - triangle a b (b * s⁻¹)

noncomputable def prismTriangle (s a b c : G) : Bar G 3 :=
  tetra a (a * s⁻¹) (b * s⁻¹) (c * s⁻¹) -
    tetra a b (b * s⁻¹) (c * s⁻¹) + tetra a b c (c * s⁻¹)

theorem d_prismTriangle (s a b c : G) :
    d 2 (prismTriangle s a b c) =
      triangle (a * s⁻¹) (b * s⁻¹) (c * s⁻¹) - triangle a b c -
        prismEdge s b c + prismEdge s a c - prismEdge s a b := by
  simp only [prismEdge, prismTriangle, map_add, map_sub, d_tetra]
  abel

theorem prismEdge_translate (s g a b : G) :
    prismEdge s (g * a) (g * b) = prismEdge s a b := by
  simp only [prismEdge, mul_assoc, triangle_translate]

noncomputable def prismPair (s a b : G) : Bar G 3 :=
  prismTriangle s 1 a (a * b) - prismTriangle s 1 b (b * a)

theorem triangle_conjugate (s a b : G) :
    triangle (1 * s⁻¹) (a * s⁻¹) ((a * b) * s⁻¹) =
      pair (s * a * s⁻¹) (s * b * s⁻¹) := by
  rw [← triangle_translate s]
  unfold pair
  congr 1 <;> group

theorem d_prismPair (s a b : G) (hab : Commute a b) :
    d 2 (prismPair s a b) =
      commutingPair (s * a * s⁻¹) (s * b * s⁻¹) - commutingPair a b := by
  have ha : prismEdge s a (a * b) = prismEdge s 1 b := by
    simpa only [mul_one] using prismEdge_translate s a 1 b
  have hb : prismEdge s b (b * a) = prismEdge s 1 a := by
    simpa only [mul_one] using prismEdge_translate s b 1 a
  simp only [prismPair, map_sub, d_prismTriangle, triangle_conjugate, ha, hb, commutingPair, pair]
  rw [hab.eq]
  abel

theorem d_fill_dilation (s a b : G) (hab : Commute a b)
    (ha : s * a * s⁻¹ = a * a) (hb : s * b * s⁻¹ = b * b) :
    d 2 (prismPair s a b + shuffle a a (b * b) - 2 • shuffle b b a) =
      3 • commutingPair a b := by
  have hab₂ := hab.mul_right hab
  simp only [map_add, map_sub, map_nsmul, d_prismPair s a b hab, ha, hb,
    d_shuffle a a (b * b) hab₂ hab₂, d_shuffle b b a hab.symm hab.symm, commutingPair]
  abel

end OctahedronBar

namespace OctahedronBar

open scoped Matrix

def rootTransvection {m : ℕ} {R : Type u} [CommRing R] {i j : Fin m}
    (hij : i ≠ j) (r : R) : Matrix.GeneralLinearGroup (Fin m) R :=
  Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.transvection hij r)

theorem rootTransvection_rankThree_fill {R : Type u} [CommRing R] (r : R) :
    ∃ x : Bar (Matrix.GeneralLinearGroup (Fin 3) R) 3,
      d 2 x = commutingPair
        (rootTransvection (i := 0) (j := 1) (by decide) (1 : R))
        (rootTransvection (i := 0) (j := 1) (by decide) r) := by
  let a := rootTransvection (i := 0) (j := 2) (m := 3) (by decide) (1 : R)
  let b := rootTransvection (i := 2) (j := 1) (m := 3) (by decide) (1 : R)
  let q := rootTransvection (i := 0) (j := 1) (m := 3) (by decide) (1 : R)
  let c := rootTransvection (i := 0) (j := 1) (m := 3) (by decide) r
  refine ⟨shuffle b a c + shuffle q (b * a) c - shuffle a b c, ?_⟩
  apply d_fill_commutator a b q c
  all_goals
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [a, b, q, c, rootTransvection, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
        Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.single, Matrix.one_apply, Matrix.add_apply] <;> ring

noncomputable def twiceDiagonal (F : Type u) [Field F] [CharZero F] :
    Matrix.GeneralLinearGroup (Fin 2) F :=
  ⟨!![2,0;0,1], !![(2 : F)⁻¹,0;0,1], by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply], by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]⟩

theorem rootTransvection_rankTwo_fill {F : Type u} [Field F] [CharZero F] (r : F) :
    ∃ x : Bar (Matrix.GeneralLinearGroup (Fin 2) F) 3,
      d 2 x = 3 • commutingPair
        (rootTransvection (i := 0) (j := 1) (by decide) (1 : F))
        (rootTransvection (i := 0) (j := 1) (by decide) r) := by
  let a := rootTransvection (i := 0) (j := 1) (m := 2) (by decide) (1 : F)
  let b := rootTransvection (i := 0) (j := 1) (m := 2) (by decide) r
  let s := twiceDiagonal F
  refine ⟨prismPair s a b + shuffle a a (b * b) - 2 • shuffle b b a, ?_⟩
  apply d_fill_dilation s a b
  all_goals
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [a, b, s, twiceDiagonal, rootTransvection,
        Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
        Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.single, Matrix.one_apply, Matrix.add_apply, Matrix.vecMul, dotProduct] <;> ring

end OctahedronBar

namespace OctahedronBar

variable {G : Type u} [Group G]

-- For every group G and a b q c s : G, assume a*b = q*(b*a),
-- a commutes with q, c commutes with a,b,q, and conjugation by s doubles
-- a,q,c and fixes b. Then three times the commutator 3-chain minus
-- the dilation 3-chain is the boundary of a rational bar 4-chain.

theorem pair_eq_single (a b : G) : pair a b = Finsupp.single ![a,b] 1 := by
  simp [pair, triangle]

theorem triple_eq_single (a b c : G) : triple a b c = Finsupp.single ![a,b,c] 1 := by
  simp [triple, tetra, mul_assoc]

noncomputable def quad (a b c e : G) : Bar G 4 :=
  Finsupp.single ![a,b,c,e] 1

theorem d_quad (a b c e : G) :
    d 3 (quad a b c e) =
      triple b c e - triple (a*b) c e + triple a (b*c) e -
        triple a b (c*e) + triple a b c := by
  classical
  rw [quad, groupHomology.inhomogeneousChains.d_single]
  have h₀ : Fin.contractNth (0 : Fin 4) (· * ·) ![a,b,c,e] = ![a*b,c,e] := by
    funext i
    fin_cases i <;> rfl
  have h₁ : Fin.contractNth (1 : Fin 4) (· * ·) ![a,b,c,e] = ![a,b*c,e] := by
    funext i
    fin_cases i <;> rfl
  have h₂ : Fin.contractNth (2 : Fin 4) (· * ·) ![a,b,c,e] = ![a,b,c*e] := by
    funext i
    fin_cases i <;> rfl
  have h₃ : Fin.contractNth (3 : Fin 4) (· * ·) ![a,b,c,e] = ![a,b,c] := by
    funext i
    fin_cases i <;> rfl
  have h₄ : (fun i : Fin 3 => ![a,b,c,e] i.succ) = ![b,c,e] := rfl
  rw [h₄]
  simp [Fin.sum_univ_succ, h₀, h₁, h₂, h₃, triple_eq_single, sub_eq_add_neg, add_assoc]
  rw [show (-1 : coeff.{u}) ^ 3 = -1 by apply ULift.ext; norm_num]
  rw [show (-1 : coeff.{u}) ^ 4 = 1 by apply ULift.ext; norm_num]
  exact congrArg (fun x : Bar G 3 => x + Finsupp.single ![a,b,c] 1)
    (Finsupp.single_neg ![a,b,c*e] (1 : coeff.{u}))

noncomputable def shuffle31 (a b c e : G) : Bar G 4 :=
  quad a b c e - quad a b e c + quad a e b c - quad e a b c

theorem d_shuffle31 (a b c e : G) (ha : Commute a e) (hb : Commute b e)
    (hc : Commute c e) :
    d 3 (shuffle31 a b c e) =
      shuffle b c e - shuffle (a*b) c e + shuffle a (b*c) e - shuffle a b e := by
  simp only [shuffle31, map_add, map_sub, d_quad, shuffle, ha.eq, hb.eq, hc.eq]
  abel

noncomputable def shuffle22 (a b c e : G) : Bar G 4 :=
  quad a b c e - quad a c b e + quad a c e b + quad c a b e - quad c a e b +
    quad c e a b

theorem d_shuffle22 (a b c e : G) (hac : Commute a c) (hae : Commute a e)
    (hbc : Commute b c) (hbe : Commute b e) :
    d 3 (shuffle22 a b c e) =
      shuffle c e b - shuffle c e (a*b) + shuffle c e a +
        shuffle a b e - shuffle a b (c*e) + shuffle a b c := by
  simp only [shuffle22, map_add, map_sub, d_quad, shuffle, hac.eq, hae.eq, hbc.eq, hbe.eq]
  abel

def conjBy (s a : G) := s * a * s⁻¹

theorem conjBy_mul (s a b : G) : conjBy s (a*b) = conjBy s a * conjBy s b := by
  unfold conjBy
  group

@[simp] theorem inv_mul_conjBy (s a : G) : s⁻¹ * conjBy s a = a * s⁻¹ := by
  unfold conjBy
  group

noncomputable def prism2 (s a b : G) : Bar G 3 :=
  triple s⁻¹ (conjBy s a) (conjBy s b) - triple a s⁻¹ (conjBy s b) +
    triple a b s⁻¹

theorem prismTriangle_eq_prism2 (s a b : G) : prismTriangle s 1 a (a*b) = prism2 s a b := by
  rw [prismTriangle, prism2]
  congr 1
  · congr 1
    · simp [tetra, triple_eq_single, conjBy, mul_assoc]
    · simp [tetra, triple_eq_single, conjBy, mul_assoc]

theorem prismPair_eq_prism2 (s a b : G) :
    prismPair s a b = prism2 s a b - prism2 s b a := by
  simp only [prismPair, prismTriangle_eq_prism2]

noncomputable def prism3 (s a b c : G) : Bar G 4 :=
  quad s⁻¹ (conjBy s a) (conjBy s b) (conjBy s c) -
    quad a s⁻¹ (conjBy s b) (conjBy s c) +
    quad a b s⁻¹ (conjBy s c) - quad a b c s⁻¹

theorem d_prism3 (s a b c : G) :
    d 3 (prism3 s a b c) =
      triple (conjBy s a) (conjBy s b) (conjBy s c) - triple a b c -
        (prism2 s b c - prism2 s (a*b) c + prism2 s a (b*c) - prism2 s a b) := by
  simp only [prism3, map_add, map_sub, d_quad, inv_mul_conjBy, prism2, conjBy_mul]
  abel

noncomputable def prismShuffle (s a b c : G) : Bar G 4 :=
  prism3 s a b c - prism3 s a c b + prism3 s c a b

theorem d_prismShuffle (s a b c : G) (hac : Commute a c) (hbc : Commute b c) :
    d 3 (prismShuffle s a b c) =
      shuffle (conjBy s a) (conjBy s b) (conjBy s c) - shuffle a b c -
        (prismPair s b c - prismPair s (a*b) c + prismPair s a c) := by
  simp only [prismShuffle, map_add, map_sub, d_prism3, shuffle, prismPair_eq_prism2,
    hac.eq, hbc.eq]
  abel

noncomputable def commutatorFill (a b q c : G) : Bar G 3 :=
  shuffle b a c + shuffle q (b*a) c - shuffle a b c

noncomputable def dilationFill (s q c : G) : Bar G 3 :=
  prismPair s q c + shuffle q q (c*c) - 2 • shuffle c c q

noncomputable def prismCommutatorFill (s a b q c : G) : Bar G 4 :=
  prismShuffle s b a c + prismShuffle s q (b*a) c - prismShuffle s a b c

theorem d_prismCommutatorFill (s a b q c : G) (hq : a*b = q*(b*a))
    (hac : Commute a c) (hbc : Commute b c) (hqc : Commute q c) :
    d 3 (prismCommutatorFill s a b q c) =
      commutatorFill (conjBy s a) (conjBy s b) (conjBy s q) (conjBy s c) -
        commutatorFill a b q c - prismPair s q c := by
  simp only [prismCommutatorFill, map_sub, map_add, d_prismShuffle s b a c hbc hac,
    d_prismShuffle s a b c hac hbc, d_prismShuffle s q (b*a) c hqc (hbc.mul_left hac),
    ← hq, commutatorFill, conjBy_mul]
  abel

noncomputable def wedge (a b c : G) : Bar G 3 :=
  shuffle a b c - shuffle b a c

noncomputable def commutatorDouble (a b q e : G) : Bar G 4 :=
  shuffle31 b a a e + shuffle31 a a b e - shuffle31 q q (b*a*a) e +
    shuffle31 q (b*a) a e - shuffle31 a b a e +
    shuffle31 q a (b*a) e - shuffle31 a q (b*a) e

theorem d_commutatorDouble (a b q e : G) (hq : a*b = q*(b*a)) (haq : Commute a q)
    (ha : Commute a e) (hb : Commute b e) (hc : Commute q e) :
    d 3 (commutatorDouble a b q e) =
      commutatorFill (a*a) b (q*q) e - 2 • commutatorFill a b q e +
        shuffle q q e - wedge q a e := by
  simp only [commutatorDouble, map_add, map_sub, commutatorFill, wedge,
    d_shuffle31 b a a e hb ha ha, d_shuffle31 a a b e ha ha hb,
    d_shuffle31 q q (b*a*a) e hc hc ((hb.mul_left ha).mul_left ha),
    d_shuffle31 q (b*a) a e hc (hb.mul_left ha) ha,
    d_shuffle31 a b a e ha hb ha, d_shuffle31 q a (b*a) e hc ha (hb.mul_left ha),
    d_shuffle31 a q (b*a) e ha hc (hb.mul_left ha), ← hq, ← mul_assoc,
    haq.eq]
  abel

noncomputable def commutatorCross (a b q c : G) : Bar G 4 :=
  shuffle22 b a c c + shuffle22 q (b*a) c c - shuffle22 a b c c

theorem d_commutatorCross (a b q c : G) (hq : a*b = q*(b*a))
    (hac : Commute a c) (hbc : Commute b c) (hqc : Commute q c) :
    d 3 (commutatorCross a b q c) =
      2 • commutatorFill a b q c - commutatorFill a b q (c*c) + shuffle c c q := by
  simp only [commutatorCross, map_sub, map_add, commutatorFill,
    d_shuffle22 b a c c hbc hbc hac hac, d_shuffle22 a b c c hac hac hbc hbc,
    d_shuffle22 q (b*a) c c hqc hqc (hbc.mul_left hac) (hbc.mul_left hac), ← hq]
  abel

noncomputable def firstComparison (s a b q c : G) : Bar G 4 :=
  prismCommutatorFill s a b q c - commutatorDouble a b q (c*c) +
    2 • commutatorCross a b q c

theorem d_firstComparison (s a b q c : G) (hq : a*b = q*(b*a))
    (haq : Commute a q) (hac : Commute a c) (hbc : Commute b c) (hqc : Commute q c)
    (ha : conjBy s a = a*a) (hb : conjBy s b = b)
    (hq' : conjBy s q = q*q) (hc : conjBy s c = c*c) :
    d 3 (firstComparison s a b q c) =
      3 • commutatorFill a b q c - dilationFill s q c + wedge q a (c*c) := by
  simp only [firstComparison, map_sub, map_add, map_nsmul,
    d_prismCommutatorFill s a b q c hq hac hbc hqc, ha, hb, hq', hc,
    d_commutatorDouble a b q (c*c) hq haq (hac.mul_right hac)
      (hbc.mul_right hbc) (hqc.mul_right hqc),
    d_commutatorCross a b q c hq hac hbc hqc, dilationFill]
  abel

end OctahedronBar

namespace OctahedronBar

variable {G : Type u} [Group G]

theorem wedge_swap (a b c : G) : wedge b a c = -wedge a b c := by
  unfold wedge
  abel

theorem wedge_rotate (a b c : G) : wedge b c a = wedge a b c := by
  unfold wedge shuffle
  abel

noncomputable def wedgeDouble (a b c : G) : Bar G 4 :=
  shuffle22 a a b c - shuffle22 a a c b

theorem d_wedgeDouble (a b c : G) (hab : Commute a b) (hac : Commute a c)
    (hbc : Commute b c) :
    d 3 (wedgeDouble a b c) = 2 • wedge a b c - wedge (a*a) b c := by
  simp only [wedgeDouble, map_sub, d_shuffle22 a a b c hab hac hab hac,
    d_shuffle22 a a c b hac hab hac hab, hbc.eq]
  rw [← wedge_rotate a b c, ← wedge_rotate (a*a) b c]
  unfold wedge
  abel

noncomputable def prismWedge (s a b c : G) : Bar G 4 :=
  prismShuffle s a b c - prismShuffle s b a c

theorem d_prismWedge (s a b c : G) (hab : Commute a b) (hac : Commute a c)
    (hbc : Commute b c) :
    d 3 (prismWedge s a b c) =
      wedge (conjBy s a) (conjBy s b) (conjBy s c) - wedge a b c := by
  simp only [prismWedge, map_sub, d_prismShuffle s a b c hac hbc,
    d_prismShuffle s b a c hbc hac, hab.eq, wedge]
  abel

noncomputable def wedgeBoundary (s a b c : G) : Bar G 4 :=
  prismWedge s a b c + wedgeDouble a (b*b) (c*c) -
    2 • wedgeDouble b a (c*c) + 4 • wedgeDouble c a b

theorem d_wedgeBoundary (s a b c : G) (hab : Commute a b) (hac : Commute a c)
    (hbc : Commute b c) (ha : conjBy s a = a*a) (hb : conjBy s b = b*b)
    (hc : conjBy s c = c*c) :
    d 3 (wedgeBoundary s a b c) = 7 • wedge a b c := by
  simp only [wedgeBoundary, map_add, map_sub, map_nsmul,
    d_prismWedge s a b c hab hac hbc, ha, hb, hc,
    d_wedgeDouble a (b*b) (c*c) (hab.mul_right hab) (hac.mul_right hac)
      ((hbc.mul_left hbc).mul_right (hbc.mul_left hbc)),
    d_wedgeDouble b a (c*c) hab.symm (hbc.mul_right hbc) (hac.mul_right hac),
    d_wedgeDouble c a b hac.symm hbc.symm hab,
    wedge_swap b (a*a) (c*c)]
  have h₁ := wedge_swap a b (c*c)
  have h₂ := wedge_swap a (b*b) (c*c)
  have h₃ := wedge_rotate c a b
  have h₄ := wedge_rotate (c*c) a b
  rw [h₁, h₂, ← h₃, ← h₄]
  abel

theorem cuspFill_comparison (s a b q c : G) (hq : a*b = q*(b*a))
    (haq : Commute a q) (hac : Commute a c) (hbc : Commute b c) (hqc : Commute q c)
    (ha : conjBy s a = a*a) (hb : conjBy s b = b)
    (hq' : conjBy s q = q*q) (hc : conjBy s c = c*c) :
    ∃ w : Bar G 4, d 3 w = 3 • commutatorFill a b q c - dilationFill s q c := by
  let v := 7 • firstComparison s a b q c - wedgeBoundary s q a (c*c)
  have hv : d 3 v = 7 • (3 • commutatorFill a b q c - dilationFill s q c) := by
    simp only [v, map_sub, map_nsmul, d_firstComparison s a b q c hq haq hac hbc hqc
      ha hb hq' hc, d_wedgeBoundary s q a (c*c) haq.symm (hqc.mul_right hqc)
      (hac.mul_right hac) hq' ha (by rw [conjBy_mul, hc])]
    abel
  refine ⟨(7 : coeff.{u})⁻¹ • v, ?_⟩
  have h7 : (7 : coeff.{u}) ≠ 0 := by
    intro h
    have hh : (7 : ℚ) = 0 := congrArg ULift.down h
    norm_num at hh
  have hcast : ((7 : ℕ) : coeff.{u}) = 7 := by norm_num
  rw [map_smul, hv, ← Nat.cast_smul_eq_nsmul coeff.{u}, hcast, ← mul_smul,
    inv_mul_cancel₀ h7, one_smul]

end OctahedronBar

namespace OctahedronBar

variable {G : Type u} [Group G]

noncomputable def transitionEdge (a a' b b' : G) : Bar G 2 :=
  triangle a a' b' - triangle a b b'

noncomputable def transitionTriangle (a a' b b' c c' : G) : Bar G 3 :=
  tetra a a' b' c' - tetra a b b' c' + tetra a b c c'

theorem d_transitionTriangle (a a' b b' c c' : G) :
    d 2 (transitionTriangle a a' b b' c c') =
      triangle a' b' c' - triangle a b c -
        transitionEdge b b' c c' + transitionEdge a a' c c' -
        transitionEdge a a' b b' := by
  simp only [transitionTriangle, transitionEdge, map_add, map_sub, d_tetra]
  abel

section
variable {ι : Type*} [Fintype ι] (e : ι → G)

noncomputable def avgTransitionEdge (a b : G) : Bar G 2 :=
  ∑ i, ∑ j, transitionEdge a (a * e i) b (b * e j)

noncomputable def avgTransitionTriangle (a b c : G) : Bar G 3 :=
  ∑ i, ∑ j, ∑ k, transitionTriangle a (a * e i) b (b * e j) c (c * e k)

theorem avgTransitionEdge_translate (g a b : G) :
    avgTransitionEdge e (g*a) (g*b) = avgTransitionEdge e a b := by
  simp only [avgTransitionEdge, transitionEdge, mul_assoc, triangle_translate]

theorem d_avgTransitionTriangle (a b c : G) :
    d 2 (avgTransitionTriangle e a b c) =
      avgTriangle (fun i => a*e i) (fun i => b*e i) (fun i => c*e i) -
      Fintype.card ι ^ 3 • triangle a b c -
      Fintype.card ι • (avgTransitionEdge e b c - avgTransitionEdge e a c +
        avgTransitionEdge e a b) := by
  classical
  simp only [avgTransitionTriangle, map_sum, d_transitionTriangle, avgTriangle,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    ← Finset.smul_sum, ← mul_smul, pow_succ, avgTransitionEdge]
  simp only [pow_zero, one_mul, ← mul_assoc, smul_add, smul_sub]
  abel

end

def squareVertex (a b : G) : Fin 4 → G := ![1, a, a*b, b]

noncomputable def squareChain (a b : G) : Bar G 2 :=
  antiTriangle 1 1 a + antiTriangle 1 a (a*b) + antiTriangle 1 (a*b) b +
    antiTriangle 1 b 1

noncomputable def squareCorrection (a b : G) : Bar G 3 :=
  tetra 1 a (a*b) a - tetra 1 b (a*b) b +
    tetra 1 1 1 a + tetra 1 a a a - tetra 1 1 1 b - tetra 1 b b b

theorem d_squareCorrection (a b : G) (hab : Commute a b) :
    d 2 (squareCorrection a b) = squareChain a b - 2 • commutingPair a b := by
  have ha : triangle a (a*b) a = triangle 1 b 1 := by
    simpa only [mul_one] using triangle_translate a 1 b 1
  have hb : triangle b (a*b) b = triangle 1 a 1 := by
    rw [hab.eq]
    simpa only [mul_one] using triangle_translate b 1 a 1
  have hc (x : G) : triangle x x x = triangle (1 : G) 1 1 := by
    simpa only [mul_one] using triangle_translate x 1 1 1
  simp only [squareCorrection, map_sub, map_add, d_tetra, ha, hb, hc, squareChain,
    antiTriangle, commutingPair, pair]
  rw [← hab.eq]
  abel

section
variable {ι : Type*} [Fintype ι] (e : ι → G)

noncomputable def squareTransition (a b : G) : Bar G 3 :=
  avgTransitionTriangle e 1 1 a - avgTransitionTriangle e 1 a 1 +
  (avgTransitionTriangle e 1 a (a*b) - avgTransitionTriangle e 1 (a*b) a) +
  (avgTransitionTriangle e 1 (a*b) b - avgTransitionTriangle e 1 b (a*b)) +
  (avgTransitionTriangle e 1 b 1 - avgTransitionTriangle e 1 1 b)

theorem d_squareTransition (a b : G) (hab : Commute a b) :
    d 2 (squareTransition e a b) =
      polygon e (fun j i => squareVertex a b j * e i) (Equiv.addRight 1) -
        Fintype.card ι ^ 3 • squareChain a b := by
  have h₁ : avgTransitionEdge e a (a*b) = avgTransitionEdge e 1 b := by
    simpa only [mul_one] using avgTransitionEdge_translate e a 1 b
  have h₂ : avgTransitionEdge e (a*b) a = avgTransitionEdge e b 1 := by
    simpa only [mul_one] using avgTransitionEdge_translate e a b 1
  have h₃ : avgTransitionEdge e (a*b) b = avgTransitionEdge e a 1 := by
    rw [hab.eq]
    simpa only [mul_one] using avgTransitionEdge_translate e b a 1
  have h₄ : avgTransitionEdge e b (a*b) = avgTransitionEdge e 1 a := by
    rw [hab.eq]
    simpa only [mul_one] using avgTransitionEdge_translate e b 1 a
  have hp : polygon e (fun j i => squareVertex a b j * e i) (Equiv.addRight 1) =
      (avgAntiTriangle e (fun i => 1*e i) (fun i => a*e i) +
       avgAntiTriangle e (fun i => a*e i) (fun i => a*b*e i) +
       avgAntiTriangle e (fun i => a*b*e i) (fun i => b*e i) +
       avgAntiTriangle e (fun i => b*e i) (fun i => 1*e i)) := by
    rw [polygon, Fin.sum_univ_four]
    rfl
  rw [hp]
  simp only [squareTransition, map_add, map_sub, d_avgTransitionTriangle, h₁, h₂, h₃, h₄,
    squareChain, antiTriangle, avgAntiTriangle, smul_add, smul_sub]
  simp only [one_mul]
  abel

theorem averagedSquare_boundary (a b : G) (hab : Commute a b) :
    ∃ t : Bar G 3,
      d 2 t = polygon e (fun j i => squareVertex a b j * e i) (Equiv.addRight 1) -
        (2 * Fintype.card ι ^ 3) • commutingPair a b := by
  refine ⟨squareTransition e a b + Fintype.card ι ^ 3 • squareCorrection a b, ?_⟩
  simp only [map_add, map_nsmul, d_squareTransition e a b hab, d_squareCorrection a b hab,
    smul_sub, ← mul_smul, Nat.mul_comm (Fintype.card ι ^ 3) 2]
  abel

end

end OctahedronBar

namespace OctahedronFaces

open OctahedronBar
open scoped Matrix BigOperators

noncomputable def upperRoot (x : GaussianInt) : upper :=
  ⟨rootTransvection (i := 0) (j := 1) (by decide) x, by
    change (rootTransvection (i := 0) (j := 1) (m := 2) (by decide) x).val 1 0 = 0
    simp [rootTransvection, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
      Matrix.SpecialLinearGroup.transvection_coe, Matrix.one_apply, Matrix.single]⟩

theorem upperRoot_val (x : GaussianInt) :
    (upperRoot x).val.val = !![1,x;0,1] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [upperRoot, rootTransvection, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
      Matrix.SpecialLinearGroup.transvection_coe, Matrix.one_apply, Matrix.single]

theorem upperRoot_add (x y : GaussianInt) : upperRoot (x+y) = upperRoot x * upperRoot y := by
  apply Subtype.ext
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change (upperRoot (x+y)).val.val i j = ((upperRoot x).val.val * (upperRoot y).val.val) i j
  rw [upperRoot_val, upperRoot_val, upperRoot_val]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem upperRoot_zero : upperRoot 0 = 1 := by
  apply Subtype.ext
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change (upperRoot 0).val.val i j = (1 : Mat) i j
  rw [upperRoot_val]
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]

noncomputable def upperDiag (p : DiagonalIndex) : upper :=
  ⟨diagonalGroup p, by
    change (diagonalGroup p).val 1 0 = 0
    rw [diagonalGroup_val, diagonalUnit]
    exact Matrix.diagonal_apply_ne _ (by decide)⟩

theorem upperDiag_add (p q : DiagonalIndex) :
    upperDiag (p+q) = upperDiag p * upperDiag q := by
  apply Subtype.ext
  apply Units.ext
  exact diagonalUnit_add p q

def squareCoordinates : Fin 4 → GaussianInt :=
  ![0,1,⟨1,1⟩,⟨0,1⟩]

theorem squareVertex_upperRoot (j : Fin 4) :
    squareVertex (upperRoot 1) (upperRoot ⟨0,1⟩) j = upperRoot (squareCoordinates j) := by
  fin_cases j
  · exact upperRoot_zero.symm
  · rfl
  · exact (upperRoot_add 1 ⟨0,1⟩).symm
  · rfl

def cuspRotation : Fin 6 → Fin 4 := ![0,2,2,2,0,1]

def cuspShift (f : Fin 6) (j : Fin 4) : DiagonalIndex :=
  (-cuspRotation f, (![![0,0,0,0], ![0,3,2,1], ![0,0,1,0],
    ![0,2,1,1], ![0,0,3,3], ![0,3,2,2]] : Fin 6 → Fin 4 → Fin 4) f j)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem cusp_rotation_matrix (f : Fin 6) (j : Fin 4) :
    cuspInverse f * basisMatrix (cusp f j) =
      diagonalUnit (cuspRotation f, 0) * !![1, squareCoordinates j; 0, 1] *
        diagonalUnit (cuspShift f j) := by
  apply Matrix.ext
  intro i k
  apply Zsqrtd.ext <;> revert f j i k <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two] <;> decide

theorem cuspLift_eq_square (f : Fin 6) (j : Fin 4) (i : DistIndex) :
    cuspLift f j i = upperDiag (cuspRotation f, 0) *
      (squareVertex (upperRoot 1) (upperRoot ⟨0,1⟩) j *
        upperDiag (cuspShift f j + i.2)) := by
  apply Subtype.ext
  apply Units.ext
  change ((edgeBasis (cusp f 0))⁻¹ * edgeDist (cusp f j) i).val =
    (diagonalGroup (cuspRotation f, 0)).val * ((squareVertex (upperRoot 1) (upperRoot ⟨0,1⟩) j).val.val *
      (diagonalGroup (cuspShift f j + i.2)).val)
  rw [squareVertex_upperRoot, upperRoot_val]
  simp only [edgeDist, Units.val_mul, cuspBasis_inv, edgeBasis_val _ (cusp_det f j),
    diagonalGroup_val, ← mul_assoc, diagonalUnit_add, cusp_rotation_matrix f j]

theorem polygon_cuspLift (f : Fin 6) :
    polygon (cuspLift f 0) (cuspLift f) (Equiv.addRight 1) =
      polygon (fun i : DistIndex => upperDiag i.2) (fun j i =>
        squareVertex (upperRoot 1) (upperRoot ⟨0,1⟩) j * upperDiag i.2)
        (Equiv.addRight 1) := by
  classical
  let p (j : Fin 4) : Equiv.Perm DistIndex :=
    (Equiv.refl Bool).prodCongr (Equiv.addLeft (cuspShift f j))
  let g := upperDiag (cuspRotation f, 0)
  let v (j : Fin 4) (i : DistIndex) :=
    squareVertex (upperRoot 1) (upperRoot ⟨0,1⟩) j * upperDiag i.2
  have h (j : Fin 4) (i : DistIndex) : cuspLift f j i = g * v j (p j i) :=
    cuspLift_eq_square f j i
  have h0 (i : DistIndex) : v 0 i = upperDiag i.2 := one_mul _
  have h' (j : Fin 4) : cuspLift f j = fun i => g * v j (p j i) := funext (h j)
  have ht (j k : Fin 4) :
      avgTriangle (cuspLift f 0) (cuspLift f j) (cuspLift f k) =
        avgTriangle (v 0) (v j) (v k) := by
    simp only [h', avgTriangle_translate]
    exact avgTriangle_reindex (v 0) (v j) (v k) (p 0) (p j) (p k)
  have hv₀ : v 0 = fun i => upperDiag i.2 := funext h0
  simp only [polygon, avgAntiTriangle, ht, hv₀, v]

theorem cuspSurface_reduction :
    ∃ t : Bar upper 3, d 2 t = upperCuspSurface -
      (6 * (2 * Fintype.card DistIndex ^ 3)) •
        commutingPair (upperRoot 1) (upperRoot ⟨0,1⟩) := by
  have hc : Commute (upperRoot 1) (upperRoot ⟨0,1⟩) := by
    show upperRoot 1 * upperRoot ⟨0,1⟩ = upperRoot ⟨0,1⟩ * upperRoot 1
    rw [← upperRoot_add, ← upperRoot_add, add_comm]
  obtain ⟨t, ht⟩ := averagedSquare_boundary (fun i : DistIndex => upperDiag i.2) _ _ hc
  refine ⟨6 • t, ?_⟩
  rw [map_nsmul, ht, smul_sub, ← mul_smul]
  congr 1
  simp only [upperCuspSurface, polygon_cuspLift, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]

end OctahedronFaces

namespace OctahedronBar

variable {G H K : Type u} [Group G] [Group H] [Group K]

noncomputable abbrev push (f : G →* H) (n : ℕ) : Bar G n →+ Bar H n :=
  Finsupp.mapDomain.addMonoidHom (fun t => f ∘ t)

theorem push_comp (f : G →* H) (g : H →* K) (n : ℕ) (v : Bar G n) :
    push g n (push f n v) = push (g.comp f) n v :=
  Finsupp.mapDomain_comp.symm

theorem push_d (f : G →* H) (n : ℕ) (v : Bar G (n+1)) :
    push f n (d n v) = d n (push f (n+1) v) := by
  let m := groupHomology.chainsMap (A := triv G) (B := triv H) f (𝟙 _)
  have hm (i : ℕ) (x : Bar G i) : m.f i x = push f i x := by
    change Finsupp.mapRange id rfl (Finsupp.mapDomain (fun t => f ∘ t) x) = _
    rw [Finsupp.mapRange_id]
    rfl
  have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (m.comm (n+1) n)) v
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  change ((groupHomology.inhomogeneousChains (triv H)).d (n+1) n).hom (m.f (n+1) v) =
    (m.f n).hom (((groupHomology.inhomogeneousChains (triv G)).d (n+1) n).hom v) at h
  rw [groupHomology.inhomogeneousChains.d_def, groupHomology.inhomogeneousChains.d_def] at h
  change d n (m.f (n+1) v) = m.f n (d n v) at h
  rw [hm, hm] at h
  exact h.symm

theorem push_triangle (f : G →* H) (a b c : G) :
    push f 2 (triangle a b c) = triangle (f a) (f b) (f c) := by
  change Finsupp.mapDomain _ _ = _
  rw [triangle, triangle, Finsupp.mapDomain_single]
  congr 1
  funext i
  fin_cases i <;> simp [Function.comp_apply]

theorem push_tetra (f : G →* H) (a b c e : G) :
    push f 3 (tetra a b c e) = tetra (f a) (f b) (f c) (f e) := by
  change Finsupp.mapDomain _ _ = _
  rw [tetra, tetra, Finsupp.mapDomain_single]
  congr 1
  funext i
  fin_cases i <;> simp [Function.comp_apply]

theorem push_pair (f : G →* H) (a b : G) :
    push f 2 (commutingPair a b) = commutingPair (f a) (f b) := by
  simp only [commutingPair, pair, map_sub, push_triangle, map_one, map_mul]

theorem push_shuffle (f : G →* H) (a b c : G) :
    push f 3 (shuffle a b c) = shuffle (f a) (f b) (f c) := by
  simp only [shuffle, triple, map_add, map_sub, push_tetra, map_one, map_mul]

theorem push_comFill (f : G →* H) (a b q c : G) :
    push f 3 (commutatorFill a b q c) = commutatorFill (f a) (f b) (f q) (f c) := by
  simp only [commutatorFill, map_add, map_sub, push_shuffle, map_mul]

theorem push_dilFill (f : G →* H) (s q c : G) :
    push f 3 (dilationFill s q c) = dilationFill (f s) (f q) (f c) := by
  simp only [dilationFill, map_add, map_sub, map_nsmul, push_shuffle, prismPair, prismTriangle,
    map_inv, push_tetra, map_mul, map_one]

open scoped Matrix

def elementaryA (R : Type u) [CommRing R] :=
  rootTransvection (m := 3) (i := 0) (j := 2) (by decide) (1 : R)

def elementaryB (R : Type u) [CommRing R] :=
  rootTransvection (m := 3) (i := 2) (j := 1) (by decide) (1 : R)

def elementary₂ {R : Type u} [CommRing R] (r : R) :=
  rootTransvection (m := 2) (i := 0) (j := 1) (by decide) r

def elementary₃ {R : Type u} [CommRing R] (r : R) :=
  rootTransvection (m := 3) (i := 0) (j := 1) (by decide) r

theorem root_map {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ}
    {i j : Fin m} (h : i ≠ j) (r : R) :
    Matrix.GeneralLinearGroup.map f (rootTransvection h r) = rootTransvection h (f r) := by
  apply Matrix.GeneralLinearGroup.ext
  intro a b
  change f ((rootTransvection h r).val a b) = (rootTransvection h (f r)).val a b
  simp only [rootTransvection, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
    Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_apply, map_add, Matrix.one_apply,
    Matrix.single_apply]
  split <;> split <;> simp_all

private theorem blockIndexZero :
    (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3).symm 0 = Sum.inl 0 := by decide

private theorem blockIndexOne :
    (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3).symm 1 = Sum.inl 1 := by decide

private theorem blockIndexTwo :
    (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3).symm 2 = Sum.inr 0 := by decide

theorem stabilize_elementary {R : Type u} [CommRing R] (r : R) :
    stabilize R 2 (elementary₂ r) = elementary₃ r := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change Matrix.fromBlocks (elementary₂ r).val 0 0 1
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) = (elementary₃ r).val i j
  fin_cases i <;> fin_cases j <;>
    simp [elementary₂, elementary₃, rootTransvection, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
      Matrix.SpecialLinearGroup.transvection_coe, Matrix.single, Matrix.one_apply,
      blockIndexZero, blockIndexOne, blockIndexTwo]

theorem twiceDiagonalStabilized_val (F : Type u) [Field F] [CharZero F] :
    (stabilize F 2 (twiceDiagonal F)).val = !![2,0,0;0,1,0;0,0,1] := by
  apply Matrix.ext
  intro i j
  change Matrix.fromBlocks (twiceDiagonal F).val 0 0 1
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) = _
  fin_cases i <;> fin_cases j <;>
    simp [twiceDiagonal, Matrix.one_apply, blockIndexZero, blockIndexOne, blockIndexTwo]

theorem twiceDiagonalStabilized_inv (F : Type u) [Field F] [CharZero F] :
    (stabilize F 2 (twiceDiagonal F))⁻¹.val = !![(2 : F)⁻¹,0,0;0,1,0;0,0,1] := by
  rw [← map_inv]
  apply Matrix.ext
  intro i j
  change Matrix.fromBlocks (twiceDiagonal F)⁻¹.val 0 0 1
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) = _
  fin_cases i <;> fin_cases j <;>
    simp [twiceDiagonal, Matrix.one_apply, blockIndexZero, blockIndexOne, blockIndexTwo]

noncomputable def integralCuspFill {R : Type u} [CommRing R] (r : R) :=
  commutatorFill (elementaryA R) (elementaryB R) (elementary₃ 1) (elementary₃ r)

noncomputable def fieldCuspFill {F : Type u} [Field F] [CharZero F] (r : F) :=
  dilationFill (twiceDiagonal F) (elementary₂ 1) (elementary₂ r)

theorem d_integralCuspFill {R : Type u} [CommRing R] (r : R) :
    d 2 (integralCuspFill r) = commutingPair (elementary₃ 1) (elementary₃ r) := by
  apply d_fill_commutator
  all_goals
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [elementaryA, elementaryB, elementary₃, rootTransvection,
        Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.SpecialLinearGroup.transvection_coe,
        Matrix.mul_apply, Fin.sum_univ_three, Matrix.single, Matrix.one_apply, Matrix.add_apply] <;> ring

theorem d_fieldCuspFill {F : Type u} [Field F] [CharZero F] (r : F) :
    d 2 (fieldCuspFill r) = 3 • commutingPair (elementary₂ 1) (elementary₂ r) := by
  apply d_fill_dilation
  all_goals
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [elementary₂, twiceDiagonal, rootTransvection, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
        Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.single, Matrix.one_apply, Matrix.add_apply, Matrix.vecMul, dotProduct] <;> ring

theorem elementaryA_val (R : Type u) [CommRing R] :
    (elementaryA R).val = !![1,0,1;0,1,0;0,0,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [elementaryA, rootTransvection, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
      Matrix.SpecialLinearGroup.transvection_coe, Matrix.single, Matrix.one_apply, Matrix.add_apply]

theorem elementaryB_val (R : Type u) [CommRing R] :
    (elementaryB R).val = !![1,0,0;0,1,0;0,1,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [elementaryB, rootTransvection, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
      Matrix.SpecialLinearGroup.transvection_coe, Matrix.single, Matrix.one_apply, Matrix.add_apply]

theorem elementary₃_val {R : Type u} [CommRing R] (r : R) :
    (elementary₃ r).val = !![1,r,0;0,1,0;0,0,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [elementary₃, rootTransvection, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
      Matrix.SpecialLinearGroup.transvection_coe, Matrix.single, Matrix.one_apply, Matrix.add_apply]

set_option maxHeartbeats 2500000 in
theorem cuspFill_comparison_matrices {R F : Type u} [CommRing R] [Field F] [CharZero F]
    (f : R →+* F) (r : R) :
    ∃ t : Bar (Matrix.GeneralLinearGroup (Fin 3) F) 4,
      d 3 t = 3 • push (Matrix.GeneralLinearGroup.map f) 3 (integralCuspFill r) -
        push (stabilize F 2) 3 (fieldCuspFill (f r)) := by
  simp only [integralCuspFill, fieldCuspFill, push_comFill, push_dilFill, elementaryA,
    elementaryB, elementary₃, root_map, map_one]
  change ∃ t, d 3 t = 3 • integralCuspFill (f r) -
    dilationFill (stabilize F 2 (twiceDiagonal F)) (stabilize F 2 (elementary₂ 1))
      (stabilize F 2 (elementary₂ (f r)))
  simp only [stabilize_elementary]
  apply cuspFill_comparison
  all_goals
    apply Units.ext
    simp only [conjBy, Units.val_mul, twiceDiagonalStabilized_val, twiceDiagonalStabilized_inv,
      elementaryA_val, elementaryB_val, elementary₃_val]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Matrix.vecMul, dotProduct] <;> ring

end OctahedronBar

namespace OctahedronBar

open scoped Matrix

theorem map_stabilize_two {R F : Type u} [CommRing R] [CommRing F] (f : R →+* F) :
    (Matrix.GeneralLinearGroup.map f).comp (stabilize R 2) =
      (stabilize F 2).comp (Matrix.GeneralLinearGroup.map f) := by
  ext x : 1
  apply Units.ext
  change (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks x.val 0 0 1)).map f =
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (x.val.map f) 0 0 1)
  have h : (Matrix.fromBlocks x.val (0 : Matrix (Fin 2) (Fin 1) R)
      (0 : Matrix (Fin 1) (Fin 2) R) 1).map f =
      Matrix.fromBlocks (x.val.map f) (0 : Matrix (Fin 2) (Fin 1) F)
        (0 : Matrix (Fin 1) (Fin 2) F) 1 := by
    simpa using Matrix.fromBlocks_map x.val (0 : Matrix (Fin 2) (Fin 1) R)
      (0 : Matrix (Fin 1) (Fin 2) R) (1 : Matrix (Fin 1) (Fin 1) R) f
  ext a b
  exact congrFun (congrFun h (finSumFinEquiv.symm a)) (finSumFinEquiv.symm b)

theorem assembleCusps {R F : Type u} [CommRing R] [Field F] [CharZero F]
    (f : R →+* F) (r : R) (m : ℕ)
    (v : Bar (Matrix.GeneralLinearGroup (Fin 2) R) 3)
    (hv : d 2 v = m • commutingPair (elementary₂ 1) (elementary₂ r)) :
    let x := 3 • push (stabilize R 2) 3 v - (3*m) • integralCuspFill r
    let y := 3 • push (Matrix.GeneralLinearGroup.map f) 3 v - m • fieldCuspFill (f r)
    d 2 x = 0 ∧ d 2 y = 0 ∧
      ∃ w : Bar (Matrix.GeneralLinearGroup (Fin 3) F) 4,
        push (Matrix.GeneralLinearGroup.map f) 3 x - push (stabilize F 2) 3 y = d 3 w := by
  dsimp only
  have hr (a : R) : Matrix.GeneralLinearGroup.map f (elementary₂ a) = elementary₂ (f a) :=
    root_map f _ _
  refine ⟨?_, ?_, ?_⟩
  · simp only [map_sub, map_nsmul, ← push_d, hv, push_pair, stabilize_elementary,
      ← mul_smul]
    rw [d_integralCuspFill r, sub_self]
  · simp only [map_sub, map_nsmul, ← push_d, hv, push_pair, hr, map_one,
      d_fieldCuspFill, ← mul_smul, Nat.mul_comm m 3, sub_self]
  · obtain ⟨t, ht⟩ := cuspFill_comparison_matrices f r
    refine ⟨-(m • t), ?_⟩
    simp only [map_sub, map_neg, map_nsmul, ht, push_comp, map_stabilize_two,
      nsmul_sub, ← mul_smul, Nat.mul_comm m 3]
    abel

end OctahedronBar

namespace OctahedronFaces

open OctahedronBar

noncomputable def correction : Bar upper 3 := Classical.choose cuspSurface_reduction

theorem correction_boundary : d 2 correction = upperCuspSurface -
    (6 * (2 * Fintype.card DistIndex ^ 3)) • commutingPair (upperRoot 1) (upperRoot ⟨0,1⟩) :=
  Classical.choose_spec cuspSurface_reduction

noncomputable def correctedCone : Bar GaussianGL 3 := barCone - push upper.subtype 3 correction

theorem correctedCone_boundary : d 2 correctedCone =
    (6 * (2 * Fintype.card DistIndex ^ 3)) •
      commutingPair (elementary₂ (1 : GaussianInt)) (elementary₂ ⟨0,1⟩) := by
  simp only [correctedCone, map_sub, ← push_d, correction_boundary,
    octahedron_boundary, map_nsmul, push_pair]
  have h : push upper.subtype 2 upperCuspSurface = cuspSurface := includeUpper_cuspSurface
  rw [h]
  change cuspSurface - (cuspSurface - _) = _
  abel

end OctahedronFaces

namespace OctahedronBar

open scoped Matrix

def upperTriangular (R : Type u) [CommRing R] [IsDomain R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) R) where
  carrier := {g | g.val 1 0 = 0}
  one_mem' := by simp [Matrix.one_apply]
  mul_mem' {g h} hg hh := by
    change g.val 1 0 = 0 at hg
    change h.val 1 0 = 0 at hh
    change (g.val * h.val) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hg, hh]
  inv_mem' {g} hg := by
    change g.val 1 0 = 0 at hg
    change g⁻¹.val 1 0 = 0
    have hdet := Matrix.GeneralLinearGroup.det_ne_zero g
    rw [Matrix.det_fin_two, hg, mul_zero, sub_zero] at hdet
    have hii : g.val 1 1 ≠ 0 := fun h => hdet (by rw [h, mul_zero])
    have h := congrArg (fun m : Matrix (Fin 2) (Fin 2) R => m 1 0) g.mul_inv
    have hz : (1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := Matrix.one_apply_ne (by decide)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hg, zero_mul, zero_add, hz] at h
    exact (mul_eq_zero.mp h).resolve_left hii

theorem elementary_upper {R : Type u} [CommRing R] [IsDomain R] (r : R) :
    elementary₂ r ∈ upperTriangular R := by
  change (elementary₂ r).val 1 0 = 0
  simp [elementary₂, rootTransvection, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
    Matrix.SpecialLinearGroup.transvection_coe, Matrix.one_apply, Matrix.single]

theorem fieldCuspFill_triangular {F : Type u} [Field F] [CharZero F] (r : F) :
    ∃ s : Bar (upperTriangular F) 3, push (upperTriangular F).subtype 3 s = fieldCuspFill r := by
  let a : upperTriangular F := ⟨elementary₂ 1, elementary_upper 1⟩
  let b : upperTriangular F := ⟨elementary₂ r, elementary_upper r⟩
  let s : upperTriangular F := ⟨twiceDiagonal F, rfl⟩
  exact ⟨dilationFill s a b, push_dilFill (upperTriangular F).subtype s a b⟩

end OctahedronBar

namespace OctahedronBar

universe v

private def raiseCoeff : coeff.{0} ≃+* coeff.{v} :=
  ULift.ringEquiv.trans ULift.ringEquiv.symm

variable {G : Type} {H : Type v} [Group G] [Group H]

noncomputable def raise (f : G →* H) (n : ℕ) : Bar G n →+ Bar H n :=
  (Finsupp.mapDomain.addMonoidHom (fun t => f ∘ t)).comp
    (Finsupp.mapRange.addMonoidHom raiseCoeff.toAddEquiv.toAddMonoidHom)

theorem raise_single (f : G →* H) (n : ℕ) (t : Fin n → G) (z : coeff.{0}) :
    raise f n (Finsupp.single t z) = Finsupp.single (f ∘ t) (raiseCoeff z) := by
  change Finsupp.mapDomain (fun t => f ∘ t) (Finsupp.mapRange raiseCoeff.toAddEquiv.toAddMonoidHom
    (map_zero raiseCoeff.toAddEquiv.toAddMonoidHom) (Finsupp.single t z)) = _
  rw [Finsupp.mapRange_single, Finsupp.mapDomain_single]
  rfl

theorem raise_d (f : G →* H) (n : ℕ) (a : Bar G (n+1)) :
    raise f n (d n a) = d n (raise f (n+1) a) := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single t z =>
    rw [groupHomology.inhomogeneousChains.d_single, raise_single,
      groupHomology.inhomogeneousChains.d_single]
    simp only [Rep.trivial_ρ_apply, map_add, map_sum, raise_single]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finsupp.smul_single, raise_single, smul_eq_mul, map_mul, map_pow, map_neg, map_one]
    congr 1
    funext i
    simp only [Function.comp_apply, Fin.contractNth]
    split_ifs <;> first | rfl | exact map_mul f _ _

theorem raise_triangle (f : G →* H) (a b c : G) :
    raise f 2 (triangle a b c) = triangle (f a) (f b) (f c) := by
  rw [triangle, triangle, raise_single, map_one]
  congr 1
  funext i
  fin_cases i <;> simp [Function.comp_apply]

theorem raise_tetra (f : G →* H) (a b c e : G) :
    raise f 3 (tetra a b c e) = tetra (f a) (f b) (f c) (f e) := by
  rw [tetra, tetra, raise_single, map_one]
  congr 1
  funext i
  fin_cases i <;> simp [Function.comp_apply]

theorem raise_pair (f : G →* H) (a b : G) :
    raise f 2 (commutingPair a b) = commutingPair (f a) (f b) := by
  simp only [commutingPair, pair, map_sub, raise_triangle, map_one, map_mul]

theorem raise_push (f : G →* H) {K : Type v} [Group K] (g : H →* K) (n : ℕ) (v : Bar G n) :
    push g n (raise f n v) = raise (g.comp f) n v := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single t z =>
    simp only [raise_single]
    exact Finsupp.mapDomain_single

end OctahedronBar

namespace OctahedronBar

variable {G : Type u} [Group G]

private noncomputable local instance : Module coeff.{u} ℝ :=
  Module.compHom ℝ ((Rat.castHom ℝ).comp ULift.ringEquiv.toRingHom)

noncomputable def evaluate (B : (Fin 3 → G) → ℝ) : Bar G 3 →ₗ[coeff.{u}] ℝ :=
  Finsupp.linearCombination _ B

theorem evaluate_single (B : (Fin 3 → G) → ℝ) (t : Fin 3 → G) (z : coeff.{u}) :
    evaluate B (Finsupp.single t z) = (z.down : ℝ) * B t := by
  rw [evaluate, Finsupp.linearCombination_single]
  rfl

noncomputable def homogeneousEvaluation (C : G → G → G → G → ℝ) : Bar G 3 →ₗ[coeff.{u}] ℝ :=
  evaluate fun t => C 1 (t 0) (t 0 * t 1) (t 0 * t 1 * t 2)

theorem homogeneousEvaluation_tetra (C : G → G → G → G → ℝ)
    (hC : ∀ g a b c e, C (g*a) (g*b) (g*c) (g*e) = C a b c e)
    (a b c e : G) : homogeneousEvaluation C (tetra a b c e) = C a b c e := by
  rw [tetra, homogeneousEvaluation, evaluate_single]
  have h₀ : ((1 : coeff.{u}).down : ℝ) = 1 := Rat.cast_one
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, h₀, one_mul]
  have hab : a⁻¹*b*(b⁻¹*c) = a⁻¹*c := by group
  have hce : a⁻¹*c*(c⁻¹*e) = a⁻¹*e := by group
  change C 1 (a⁻¹*b) (a⁻¹*b*(b⁻¹*c)) (a⁻¹*b*(b⁻¹*c)*(c⁻¹*e)) = _
  rw [hab, hce, ← inv_mul_cancel a]
  exact hC a⁻¹ a b c e

theorem homogeneousEvaluation_boundary (C : G → G → G → G → ℝ)
    (hl : ∀ g a b c e, C (g*a) (g*b) (g*c) (g*e) = C a b c e)
    (hc : ∀ a b c e h, C b c e h - C a c e h + C a b e h - C a b c h + C a b c e = 0)
    (v : Bar G 4) : homogeneousEvaluation C (d 3 v) = 0 := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  | single t z =>
    let a := t 0
    let b := t 1
    let c := t 2
    let e := t 3
    have ht : t = ![a,b,c,e] := by ext i; fin_cases i <;> rfl
    have hz : Finsupp.single t z = z • quad a b c e := by
      rw [quad, Finsupp.smul_single, smul_eq_mul, mul_one, ← ht]
    rw [hz, map_smul, map_smul, d_quad]
    simp only [map_add, map_sub, triple, homogeneousEvaluation_tetra _ hl]
    have hh := hc 1 a (a*b) (a*b*c) (a*b*c*e)
    rw [← hl a 1 b (b*c) (b*c*e)]
    simpa only [mul_one, mul_assoc, smul_zero] using congrArg (z • ·) hh

theorem homogeneousEvaluation_vanish_on_push {H : Type u} [Group H] (f : H →* G)
    (C : G → G → G → G → ℝ)
    (hl : ∀ g a b c e, C (g*a) (g*b) (g*c) (g*e) = C a b c e)
    (hz : ∀ a b c e, C (f a) (f b) (f c) (f e) = 0) (v : Bar H 3) :
    homogeneousEvaluation C (push f 3 v) = 0 := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  | single t z =>
    change homogeneousEvaluation C (Finsupp.mapDomain (fun t => f ∘ t) (Finsupp.single t z)) = _
    rw [Finsupp.mapDomain_single, homogeneousEvaluation, evaluate_single, Function.comp_apply,
      Function.comp_apply, Function.comp_apply, ← map_one f, ← map_mul, ← map_mul, hz, mul_zero]

end OctahedronBar

namespace OctahedronFaces

open OctahedronBar

theorem anchor_first (f : Fin 8) (b : Bool) :
    (hexagon f (anchorIndex b)).1 = (hexagon f 0).1 := by
  revert f b
  decide

variable {F : Type u} [Field F] [CharZero F]

theorem gaussianCone_evaluation (p : GaussianInt →+* F)
    (C : Matrix.GeneralLinearGroup (Fin 2) F → Matrix.GeneralLinearGroup (Fin 2) F →
      Matrix.GeneralLinearGroup (Fin 2) F → Matrix.GeneralLinearGroup (Fin 2) F → ℝ)
    (hl : ∀ g a b c e, C (g*a) (g*b) (g*c) (g*e) = C a b c e) (D : ℝ)
    (hhex : ∀ (f : Fin 8) (j k : Fin 6) (h a b : DistIndex),
      C 1 (Matrix.GeneralLinearGroup.map p (hexAnchor f h))
        (Matrix.GeneralLinearGroup.map p (edgeDist (hexagon f j) a))
        (Matrix.GeneralLinearGroup.map p (edgeDist (hexagon f k) b)) =
          (shapeSign 0 (hexagon f 0).1 (hexagon f j).1 (hexagon f k).1 : ℝ) * D)
    (hcusp : ∀ (f : Fin 6) (j k : Fin 4) (h a b : DistIndex),
      C 1 (Matrix.GeneralLinearGroup.map p (cuspAnchor f h))
        (Matrix.GeneralLinearGroup.map p (edgeDist (cusp f j) a))
        (Matrix.GeneralLinearGroup.map p (edgeDist (cusp f k) b)) = 0) :
    homogeneousEvaluation C (raise (Matrix.GeneralLinearGroup.map p) 3 barCone) =
      -8 * (Fintype.card DistIndex : ℝ)^3 * D := by
  have next₆ (k : Fin 6) : Equiv.addRight 1 k = k + 1 := rfl
  have next₄ (k : Fin 4) : Equiv.addRight 1 k = k + 1 := rfl
  simp only [barCone, conePolygon, avgAntiTetra, antiTetra, map_add, map_sum,
    map_sub, raise_tetra, map_one, homogeneousEvaluation_tetra _ hl, hhex, hcusp,
    sub_self, Finset.sum_const_zero, add_zero, next₆, next₄]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hterm (f : Fin 8) (j : Fin 6) :
      (Fintype.card DistIndex : ℝ) * ((Fintype.card DistIndex : ℝ) *
        ((Fintype.card DistIndex : ℝ) *
          ((shapeSign 0 (hexagon f 0).1 (hexagon f j).1 (hexagon f (j+1)).1 : ℝ) * D -
          (shapeSign 0 (hexagon f 0).1 (hexagon f (j+1)).1 (hexagon f j).1 : ℝ) * D))) =
          (idealTriangleCoefficient 0 (hexagon f 0).1 (hexagon f j).1 (hexagon f (j+1)).1 : ℝ) *
            ((Fintype.card DistIndex : ℝ)^3 * D) := by
    simp only [idealTriangleCoefficient, Int.cast_sub]
    ring
  simp only [hterm, ← Finset.sum_mul, ← Int.cast_sum, normalized_volume_coefficient]
  norm_num <;> ring

end OctahedronFaces

namespace OctahedronBar

universe v

theorem elementary_gaussian_map {R : Type v} [CommRing R] (p : GaussianInt →+* R)
    (a : GaussianInt) :
    Matrix.GeneralLinearGroup.map p (elementary₂ a) = elementary₂ (p a) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change p ((elementary₂ a).val i j) = (elementary₂ (p a)).val i j
  simp only [elementary₂, rootTransvection, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
    Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_apply, map_add, Matrix.one_apply,
    Matrix.single_apply]
  split <;> split <;> simp_all

end OctahedronBar

namespace OctahedronFaces

open OctahedronBar

variable {R F : Type u} [CommRing R] [Field F] [CharZero F]

noncomputable def upperMap (p : GaussianInt →+* F) : upper →* upperTriangular F where
  toFun g := ⟨Matrix.GeneralLinearGroup.map p g.val, by
    change p (g.val.val 1 0) = 0
    have h : g.val.val 1 0 = 0 := g.property
    rw [h, map_zero]⟩
  map_one' := Subtype.ext (map_one (Matrix.GeneralLinearGroup.map p))
  map_mul' g h := Subtype.ext (map_mul (Matrix.GeneralLinearGroup.map p) g.val h.val)

theorem correctedCone_raised_boundary (p : GaussianInt →+* R) :
    d 2 (raise (Matrix.GeneralLinearGroup.map p) 3 correctedCone) =
      (6 * (2 * Fintype.card DistIndex ^ 3)) •
        commutingPair (elementary₂ 1) (elementary₂ (p ⟨0,1⟩)) := by
  rw [← raise_d, correctedCone_boundary, map_nsmul, raise_pair,
    elementary_gaussian_map, elementary_gaussian_map, map_one]

structure GaussianDetector (p : GaussianInt →+* F) where
  C : Matrix.GeneralLinearGroup (Fin 2) F → Matrix.GeneralLinearGroup (Fin 2) F →
    Matrix.GeneralLinearGroup (Fin 2) F → Matrix.GeneralLinearGroup (Fin 2) F → ℝ
  leftInvariant : ∀ g a b c e, C (g*a) (g*b) (g*c) (g*e) = C a b c e
  cocycle : ∀ a b c e h, C b c e h - C a c e h + C a b e h - C a b c h + C a b c e = 0
  vanishUpper : ∀ a b c e : upperTriangular F, C a.val b.val c.val e.val = 0
  value : ℝ
  value_ne_zero : value ≠ 0
  hexagonValue : ∀ (f : Fin 8) (j k : Fin 6) (h a b : DistIndex),
    C 1 (Matrix.GeneralLinearGroup.map p (hexAnchor f h))
      (Matrix.GeneralLinearGroup.map p (edgeDist (hexagon f j) a))
      (Matrix.GeneralLinearGroup.map p (edgeDist (hexagon f k) b)) =
        (shapeSign 0 (hexagon f 0).1 (hexagon f j).1 (hexagon f k).1 : ℝ) * value
  cuspValue : ∀ (f : Fin 6) (j k : Fin 4) (h a b : DistIndex),
    C 1 (Matrix.GeneralLinearGroup.map p (cuspAnchor f h))
      (Matrix.GeneralLinearGroup.map p (edgeDist (cusp f j) a))
      (Matrix.GeneralLinearGroup.map p (edgeDist (cusp f k) b)) = 0

theorem gaussian_correctedCone_evaluation (p : GaussianInt →+* F) (B : GaussianDetector p) :
    homogeneousEvaluation B.C (raise (Matrix.GeneralLinearGroup.map p) 3 correctedCone) =
      -8 * (Fintype.card DistIndex : ℝ)^3 * B.value := by
  have hc :
      raise (Matrix.GeneralLinearGroup.map p) 3 (push upper.subtype 3 correction) =
        push (upperTriangular F).subtype 3 (raise (upperMap p) 3 correction) := by
    -- Both sides are reindexing by the same composite group map, followed by
    -- the same map on the coefficient ring.
    classical
    generalize correction = c
    induction c using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | single t z =>
      change raise (Matrix.GeneralLinearGroup.map p) 3
        (Finsupp.mapDomain (fun s => upper.subtype ∘ s) (Finsupp.single t z)) = _
      rw [Finsupp.mapDomain_single, raise_single, raise_push, raise_single]
      rfl
  rw [correctedCone, map_sub, map_sub, hc,
    homogeneousEvaluation_vanish_on_push _ _ B.leftInvariant B.vanishUpper, sub_zero]
  exact gaussianCone_evaluation p B.C B.leftInvariant B.value B.hexagonValue B.cuspValue

theorem gaussianCycles (e : GaussianInt →+* R) (f : R →+* F) (B : GaussianDetector (f.comp e)) :
    ∃ (x : Bar (Matrix.GeneralLinearGroup (Fin 3) R) 3)
      (y : Bar (Matrix.GeneralLinearGroup (Fin 2) F) 3)
      (w : Bar (Matrix.GeneralLinearGroup (Fin 3) F) 4),
      d 2 x = 0 ∧ d 2 y = 0 ∧
      push (Matrix.GeneralLinearGroup.map f) 3 x - push (stabilize F 2) 3 y = d 3 w ∧
      homogeneousEvaluation B.C y ≠ 0 := by
  let v := raise (Matrix.GeneralLinearGroup.map e) 3 correctedCone
  let r := e ⟨0,1⟩
  let m := 6 * (2 * Fintype.card DistIndex ^ 3)
  have hv : d 2 v = m • commutingPair (elementary₂ 1) (elementary₂ r) :=
    correctedCone_raised_boundary e
  obtain ⟨hx, hy, w, hw⟩ := assembleCusps f r m v hv
  refine ⟨_, _, w, hx, hy, hw, ?_⟩
  have hmap : (Matrix.GeneralLinearGroup.map (n := Fin 2) f).comp (Matrix.GeneralLinearGroup.map e) =
      Matrix.GeneralLinearGroup.map (f.comp e) := rfl
  change homogeneousEvaluation B.C (3 • push (Matrix.GeneralLinearGroup.map f) 3 v -
      m • fieldCuspFill (f r)) ≠ 0
  obtain ⟨s, hs⟩ := fieldCuspFill_triangular (f r)
  rw [map_sub, map_nsmul, map_nsmul, ← hs,
    homogeneousEvaluation_vanish_on_push (upperTriangular F).subtype _ B.leftInvariant B.vanishUpper,
    smul_zero, sub_zero]
  dsimp only [v]
  rw [raise_push, hmap, gaussian_correctedCone_evaluation, nsmul_eq_mul]
  have hcard : (Fintype.card DistIndex : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos (α := DistIndex)))
  have hcoeff : (-8 : ℝ) * (Fintype.card DistIndex : ℝ)^3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ hcard)
  exact mul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) (mul_ne_zero hcoeff B.value_ne_zero)

end OctahedronFaces

namespace GaussianChainBridge

private abbrev triv (G : Type u) [Group G] := Rep.trivial (ULift.{u} ℤ) G (ULift.{u} ℤ)

private abbrev intBar (G : Type u) (n : ℕ) := (Fin n → G) →₀ ULift.{u} ℤ

private noncomputable abbrev intD {G : Type u} [Group G] (n : ℕ) :=
  (groupHomology.inhomogeneousChains.d (triv G) n).hom

private noncomputable abbrev intPush {G H : Type u} [Group G] [Group H] (f : G →* H) (n : ℕ) :
    intBar G n →+ intBar H n := Finsupp.mapDomain.addMonoidHom fun t => f ∘ t

private noncomputable abbrev intChain {G : Type u} [Group G] :=
  groupHomology.inhomogeneousChains (triv G)

private noncomputable def intCycle {G : Type u} [Group G] (v : intBar G 3) (hv : intD 2 v = 0) :
    (intChain (G := G)).cycles 3 :=
  (intChain (G := G)).cyclesMk v 2 (ChainComplex.next_nat_succ 2) hv

private theorem intCycle_val {G : Type u} [Group G] (v : intBar G 3) (hv : intD 2 v = 0) :
    (intChain (G := G)).iCycles 3 (intCycle v hv) = v := by
  exact (intChain (G := G)).i_cyclesMk v 2 (ChainComplex.next_nat_succ 2) hv

private local instance : Module (ULift.{u} ℤ) (ULift.{u} ℝ) :=
  Module.compHom _ ((Int.castRingHom (ULift.{u} ℝ)).comp ULift.ringEquiv.toRingHom)

private theorem detect_intCycle
    {G : Type u} [Group G] (v : intBar G 3) (hv : intD 2 v = 0)
    (ℓ : intBar G 3 →+ ℝ) (hℓ : ∀ w, ℓ (intD 3 w) = 0) (hne : ℓ v ≠ 0) :
    ∀ m : ℕ, 0 < m → m • (groupHomology.π (triv G) 3).hom (intCycle v hv) ≠ 0 := by
  let P := intChain (G := G)
  let L : intBar G 3 →ₗ[ULift.{u} ℤ] ULift.{u} ℝ :=
    { toFun := fun x => ULift.up (ℓ x)
      map_add' := fun x y => by apply ULift.ext; exact map_add ℓ x y
      map_smul' := fun r x => by
        have h (y : intBar G 3) : r • y = r.down • y := rfl
        apply ULift.ext
        change ℓ (r • x) = (r.down : ℝ) * ℓ x
        rw [h, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]; rfl }
  let E := P.iCycles 3 ≫ ModuleCat.ofHom L
  have he : P.toCycles 4 3 ≫ E = 0 := by
    dsimp only [E]
    rw [← Category.assoc, P.toCycles_i]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    apply ULift.ext
    exact hℓ w
  let e := P.homologyIsCokernel 4 3 ((ComplexShape.down ℕ).prev_eq' rfl)
  let k := e.desc (CokernelCofork.ofπ E he)
  have hk : P.homologyπ 3 ≫ k = E := Cofork.IsColimit.π_desc e
  have hkv : (k ((groupHomology.π (triv G) 3).hom (intCycle v hv))).down = ℓ v := by
    have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hk) (intCycle v hv)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    change k ((groupHomology.π (triv G) 3).hom (intCycle v hv)) =
      ULift.up (ℓ (P.iCycles 3 (intCycle v hv))) at h
    rw [h, intCycle_val]
  intro m hm hzero
  let K : integralHomology G 3 →+ ULift.{u} ℝ := k.hom.toAddMonoidHom
  have hh := congrArg K hzero
  rw [map_nsmul, map_zero] at hh
  have hh := congrArg ULift.down hh
  change m • (k ((groupHomology.π (triv G) 3).hom (intCycle v hv))).down = 0 at hh
  rw [hkv, nsmul_eq_mul] at hh
  exact (mul_ne_zero (by exact_mod_cast (Nat.ne_of_gt hm)) hne) hh

private theorem compare_intCycle
    {G H K : Type u} [Group G] [Group H] [Group K]
    (f : G →* K) (g : H →* K) (x : intBar G 3) (y : intBar H 3) (w : intBar K 4)
    (hx : intD 2 x = 0) (hy : intD 2 y = 0)
    (h : intPush f 3 x - intPush g 3 y = intD 3 w) :
    (integralHomologyMap f 3).hom ((groupHomology.π (triv G) 3).hom (intCycle x hx)) =
      (integralHomologyMap g 3).hom ((groupHomology.π (triv H) 3).hom (intCycle y hy)) := by
  let fm := groupHomology.chainsMap (A := triv G) (B := triv K) f (𝟙 _)
  let gm := groupHomology.chainsMap (A := triv H) (B := triv K) g (𝟙 _)
  let P := intChain (G := K)
  have hmap {J : Type u} [Group J] (r : J →* K) (v : intBar J 3) (hv : intD 2 v = 0) :
      P.iCycles 3 ((HomologicalComplex.cyclesMap
        (groupHomology.chainsMap (A := triv J) (B := triv K) r (𝟙 _)) 3).hom (intCycle v hv)) =
        intPush r 3 v := by
    let rm := groupHomology.chainsMap (A := triv J) (B := triv K) r (𝟙 _)
    have he := DFunLike.congr_fun
      (congrArg ModuleCat.Hom.hom (HomologicalComplex.cyclesMap_i rm 3)) (intCycle v hv)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at he
    change P.iCycles 3 ((HomologicalComplex.cyclesMap rm 3).hom (intCycle v hv)) =
      rm.f 3 ((intChain (G := J)).iCycles 3 (intCycle v hv)) at he
    rw [he, intCycle_val]
    change Finsupp.mapRange id rfl (intPush r 3 v) = intPush r 3 v
    rw [Finsupp.mapRange_id]
  have hcycle : (HomologicalComplex.cyclesMap fm 3).hom (intCycle x hx) -
    (HomologicalComplex.cyclesMap gm 3).hom (intCycle y hy) = (P.toCycles 4 3).hom w := by
    apply (ModuleCat.mono_iff_injective (P.iCycles 3)).1 inferInstance
    simp only [map_sub, fm, gm, hmap]
    have he := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (P.toCycles_i (i := 4) (j := 3))) w
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at he
    exact h.trans he.symm
  have he := congrArg (P.homologyπ 3).hom hcycle
  have hz := DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom (P.toCycles_comp_homologyπ 4 3)) w
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at hz
  rw [map_sub, hz, sub_eq_zero] at he
  have hf := groupHomology.π_map_apply (A := triv G) (B := triv K) f (𝟙 _) 3 (intCycle x hx)
  have hg := groupHomology.π_map_apply (A := triv H) (B := triv K) g (𝟙 _) 3 (intCycle y hy)
  exact hf.trans (he.trans hg.symm)

private abbrev trivQ (G : Type u) [Group G] := Rep.trivial (ULift.{u} ℚ) G (ULift.{u} ℚ)

private def intToRat : ULift.{u} ℤ →+* ULift.{u} ℚ :=
  ULift.ringEquiv.symm.toRingHom.comp ((Int.castRingHom ℚ).comp ULift.ringEquiv.toRingHom)

private noncomputable def chainRat {T : Type u} : (T →₀ ULift.{u} ℤ) →+ (T →₀ ULift.{u} ℚ) :=
  Finsupp.mapRange.addMonoidHom intToRat.toAddMonoidHom

private theorem chainRat_injective {T : Type u} :
    Function.Injective (chainRat (T := T)) :=
  Finsupp.mapRange_injective _ (map_zero intToRat.toAddMonoidHom) (ULift.ringEquiv.symm.injective.comp
    (Int.cast_injective.comp ULift.ringEquiv.injective))

private theorem chainRat_d {G : Type u} [Group G] (n : ℕ)
    (a : (Fin (n + 1) → G) →₀ ULift.{u} ℤ) :
    chainRat (groupHomology.inhomogeneousChains.d (triv G) n a) =
      groupHomology.inhomogeneousChains.d (trivQ G) n (chainRat a) := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single t z =>
    have single_eq {T : Type u} (s : T) (v : ULift.{u} ℤ) :
        chainRat (Finsupp.single s v) = Finsupp.single s (intToRat v) :=
      Finsupp.mapRange_single (hf := map_zero intToRat.toAddMonoidHom)
    rw [groupHomology.inhomogeneousChains.d_single, single_eq,
      groupHomology.inhomogeneousChains.d_single]
    simp only [Rep.trivial_ρ_apply, map_add, map_sum, single_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finsupp.smul_single, single_eq]
    congr 1
    simp only [smul_eq_mul, map_mul, map_pow, map_neg, map_one]

private theorem chainRat_clear {T : Type u} (b : T →₀ ULift.{u} ℚ) :
    ∃ (m : ℕ) (a : T →₀ ULift.{u} ℤ), 0 < m ∧ chainRat a = m • b := by
  classical
  let m := ∏ t ∈ b.support, (b t).down.den
  let f : ULift.{u} ℚ → ULift.{u} ℤ := fun x => ULift.up
    (((m / x.down.den : ℕ) : ℤ) * x.down.num)
  have hf : f 0 = 0 := by
    apply ULift.ext
    simp [f]
  refine ⟨m, Finsupp.mapRange f hf b, Finset.prod_pos fun t _ => (b t).down.den_pos, ?_⟩
  apply Finsupp.ext
  intro t
  change (Finsupp.mapRange intToRat.toAddMonoidHom (map_zero _) (Finsupp.mapRange f hf b)) t =
    (m • b) t
  simp only [Finsupp.mapRange_apply, Finsupp.smul_apply]
  change intToRat (f (b t)) = m • b t
  by_cases ht : t ∈ b.support
  · have hd : (b t).down.den ∣ m := Finset.dvd_prod_of_mem _ ht
    apply ULift.ext
    let q := (b t).down
    change ((((m / q.den : ℕ) : ℤ) * q.num : ℤ) : ℚ) = m • q
    rw [Int.cast_mul, Int.cast_natCast, nsmul_eq_mul]
    have hmul : ((m / q.den : ℕ) : ℚ) * (q.den : ℚ) = m := by
      exact_mod_cast Nat.div_mul_cancel hd
    have hnum : (q.num : ℚ) = (q.den : ℚ) * q := by
      rw [mul_comm]
      exact (div_eq_iff (by exact_mod_cast q.den_ne_zero)).1 q.num_div_den
    rw [hnum, ← mul_assoc, hmul]
  · rw [Finsupp.notMem_support_iff.mp ht, hf, map_zero, smul_zero]

private theorem chainRat_mapDomain {S T : Type u} (f : S → T) (x : S →₀ ULift.{u} ℤ) :
    chainRat (Finsupp.mapDomain f x) = Finsupp.mapDomain f (chainRat x) := by
  classical
  let mi : (S →₀ ULift.{u} ℤ) →+ (T →₀ ULift.{u} ℤ) := Finsupp.mapDomain.addMonoidHom f
  let mq : (S →₀ ULift.{u} ℚ) →+ (T →₀ ULift.{u} ℚ) := Finsupp.mapDomain.addMonoidHom f
  change chainRat (mi x) = mq (chainRat x)
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single s z =>
    change chainRat (Finsupp.mapDomain f (Finsupp.single s z)) =
      Finsupp.mapDomain f (chainRat (Finsupp.single s z))
    have hs {K : Type u} (k : K) :
        chainRat (Finsupp.single k z) = Finsupp.single k (intToRat z) :=
      Finsupp.mapRange_single (hf := map_zero intToRat.toAddMonoidHom)
    simp only [Finsupp.mapDomain_single, hs]

private theorem chainRat_clear_three {S T U : Type u}
    (x : S →₀ ULift.{u} ℚ) (y : T →₀ ULift.{u} ℚ) (z : U →₀ ULift.{u} ℚ) :
    ∃ (m : ℕ) (a : S →₀ ULift.{u} ℤ) (b : T →₀ ULift.{u} ℤ) (c : U →₀ ULift.{u} ℤ),
      0 < m ∧ chainRat a = m • x ∧ chainRat b = m • y ∧ chainRat c = m • z := by
  obtain ⟨p, a, hp, ha⟩ := chainRat_clear x
  obtain ⟨q, b, hq, hb⟩ := chainRat_clear y
  obtain ⟨r, c, hr, hc⟩ := chainRat_clear z
  refine ⟨p*q*r, (q*r) • a, (p*r) • b, (p*q) • c,
    Nat.mul_pos (Nat.mul_pos hp hq) hr, ?_, ?_, ?_⟩
  · rw [map_nsmul, ha, ← mul_smul, show q * r * p = p * q * r by ac_rfl]
  · rw [map_nsmul, hb, ← mul_smul, show p * r * q = p * q * r by ac_rfl]
  · rw [map_nsmul, hc, ← mul_smul]

private noncomputable abbrev barReindex {R G H : Type u} [AddCommMonoid R] [Group G] [Group H]
    (f : G →* H) (n : ℕ) : ((Fin n → G) →₀ R) →+ ((Fin n → H) →₀ R) :=
  Finsupp.mapDomain.addMonoidHom (fun t => f ∘ t)

private theorem integralize_comparison {G H K : Type u} [Group G] [Group H] [Group K]
    (f : G →* K) (g : H →* K)
    (x : (Fin 3 → G) →₀ ULift.{u} ℚ) (y : (Fin 3 → H) →₀ ULift.{u} ℚ)
    (w : (Fin 4 → K) →₀ ULift.{u} ℚ)
    (hx : groupHomology.inhomogeneousChains.d (trivQ G) 2 x = 0)
    (hy : groupHomology.inhomogeneousChains.d (trivQ H) 2 y = 0)
    (hw : barReindex f 3 x - barReindex g 3 y =
      groupHomology.inhomogeneousChains.d (trivQ K) 3 w) :
    ∃ (m : ℕ) (a : (Fin 3 → G) →₀ ULift.{u} ℤ) (b : (Fin 3 → H) →₀ ULift.{u} ℤ)
      (c : (Fin 4 → K) →₀ ULift.{u} ℤ), 0 < m ∧ chainRat a = m • x ∧ chainRat b = m • y ∧
        groupHomology.inhomogeneousChains.d (triv G) 2 a = 0 ∧
        groupHomology.inhomogeneousChains.d (triv H) 2 b = 0 ∧
        barReindex f 3 a - barReindex g 3 b = groupHomology.inhomogeneousChains.d (triv K) 3 c := by
  obtain ⟨m, a, b, c, hm, ha, hb, hc⟩ := chainRat_clear_three x y w
  refine ⟨m, a, b, c, hm, ha, hb, ?_, ?_, ?_⟩
  · apply chainRat_injective
    rw [chainRat_d, ha, map_zero]
    exact (map_nsmul (groupHomology.inhomogeneousChains.d (trivQ G) 2).hom m x).trans
      (by rw [hx, smul_zero])
  · apply chainRat_injective
    rw [chainRat_d, hb, map_zero]
    exact (map_nsmul (groupHomology.inhomogeneousChains.d (trivQ H) 2).hom m y).trans
      (by rw [hy, smul_zero])
  · apply chainRat_injective
    rw [map_sub, chainRat_d, hc]
    have hfa : chainRat (barReindex f 3 a) = barReindex f 3 (chainRat a) :=
      chainRat_mapDomain (fun t => f ∘ t) a
    have hgb : chainRat (barReindex g 3 b) = barReindex g 3 (chainRat b) :=
      chainRat_mapDomain (fun t => g ∘ t) b
    rw [hfa, hgb, ha, hb, map_nsmul, map_nsmul,
      ← nsmul_sub, hw]
    exact (map_nsmul (groupHomology.inhomogeneousChains.d (trivQ K) 3).hom m w).symm

theorem counterexample_from_bar_cycles
    {G H J K : Type u} [Group G] [Group H] [Group J] [Group K]
    (f : G →* K) (g : H →* K) (j : J →* H)
    (torsion : ∀ z : integralHomology J 3, ∃ m : ℕ, 0 < m ∧ m • z = 0)
    (x : (Fin 3 → G) →₀ ULift.{u} ℚ) (y : (Fin 3 → H) →₀ ULift.{u} ℚ)
    (w : (Fin 4 → K) →₀ ULift.{u} ℚ)
    (hx : groupHomology.inhomogeneousChains.d (trivQ G) 2 x = 0)
    (hy : groupHomology.inhomogeneousChains.d (trivQ H) 2 y = 0)
    (hw : barReindex f 3 x - barReindex g 3 y =
      groupHomology.inhomogeneousChains.d (trivQ K) 3 w)
    (ℓ : ((Fin 3 → H) →₀ ULift.{u} ℚ) →+ ℝ)
    (hℓ : ∀ w, ℓ (groupHomology.inhomogeneousChains.d (trivQ H) 3 w) = 0)
    (hval : ℓ y ≠ 0) :
    ∃ a : integralHomology G 3, ∃ b : integralHomology H 3,
      (integralHomologyMap g 3).hom b = (integralHomologyMap f 3).hom a ∧
        ∀ z : integralHomology J 3, (integralHomologyMap j 3).hom z ≠ b := by
  obtain ⟨m, a, b, c, hm, _, hb, ha0, hb0, hc⟩ :=
    integralize_comparison f g x y w hx hy hw
  refine ⟨(groupHomology.π (triv G) 3).hom (intCycle a ha0),
    (groupHomology.π (triv H) 3).hom (intCycle b hb0),
    (compare_intCycle f g a b c ha0 hb0 hc).symm, fun z hz => ?_⟩
  have hdet := detect_intCycle b hb0 (ℓ.comp chainRat)
    (fun v => show ℓ (chainRat (intD 3 v)) = 0 by rw [chainRat_d]; exact hℓ _)
    (show ℓ (chainRat b) ≠ 0 by
      rw [hb, map_nsmul, nsmul_eq_mul]
      exact mul_ne_zero (by exact_mod_cast Nat.ne_of_gt hm) hval)
  obtain ⟨p, hp, hpz⟩ := torsion z
  apply hdet p hp
  rw [← hz, ← map_nsmul, hpz, map_zero]

end GaussianChainBridge

private abbrev liftGaussian : GaussianInt →+* Gauss.{u} :=
  ULift.ringEquiv.symm.toRingHom

private noncomputable abbrev gaussInclusion : GaussianInt →+* GaussFrac.{u} :=
  (algebraMap Gauss.{u} GaussFrac.{u}).comp liftGaussian

set_option maxHeartbeats 1500000 in
private theorem refutes_with_gaussian_detector
    (hPSL : Subsingleton (groupHomology (trivQ GaussPSL.{u}) 3))
    (B : OctahedronFaces.GaussianDetector (gaussInclusion.{u})) :
    ¬ (type_of% @OMA.S_mo_333719.main.{u}) := by
  intro h
  let f := algebraMap Gauss.{u} GaussFrac.{u}
  obtain ⟨x, y, w, hx, hy, hw, hne⟩ := OctahedronFaces.gaussianCycles liftGaussian f B
  obtain ⟨a, b, hab, hnot⟩ :=
    GaussianChainBridge.counterexample_from_bar_cycles
      (Matrix.GeneralLinearGroup.map f) (stabilize GaussFrac.{u} 2)
      (Matrix.GeneralLinearGroup.map f) (gaussRankTwoTorsion hPSL) x y w hx hy hw
      (OctahedronBar.homogeneousEvaluation B.C).toAddMonoidHom
      (OctahedronBar.homogeneousEvaluation_boundary B.C B.leftInvariant B.cocycle) hne
  obtain ⟨z, hz⟩ := h Gauss.{u} GaussFrac.{u} 2 3 a b hab
  exact hnot z hz

namespace OctahedronFaces

open scoped Matrix

theorem edgeDist_first_column (e : TruncatedVertex) (h : (basisMatrix e).det.norm = 1)
    (i : DistIndex) (r : Fin 2) :
    (edgeDist e i).val r 0 = gaussianUnit i.2.1 * representative e.1 r := by
  rw [edgeDist, Units.val_mul, edgeBasis_val e h, diagonalGroup_val]
  simp [diagonalUnit, Matrix.mul_diagonal, basisMatrix, mul_comm]

theorem gaussianUnit_ne_zero (i : Fin 4) : gaussianUnit i ≠ 0 := by
  intro h
  have hh := gaussianUnit_norm i
  rw [h, show (0 : GaussianInt).norm = 0 from rfl] at hh
  exact zero_ne_one hh

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
theorem hexagon_full_shapeOrbit (f : Fin 8) (j k : Fin 6) :
    allDistinct 0 (hexagon f 0).1 (hexagon f j).1 (hexagon f k).1 →
    shapeOrbit 0 (hexagon f 0).1 (hexagon f j).1 (hexagon f k).1 := by
  revert f j k
  decide

end OctahedronFaces

section VolumeAnalysis
noncomputable section
open Filter Set MeasureTheory
open scoped Interval Topology Polynomial
namespace GaussianVolume

private def integrand (t : ℝ) := Real.log 2 + Real.log (Real.sin t)

private theorem integrable (a b : ℝ) : IntervalIntegrable integrand volume a b :=
  intervalIntegrable_const.add intervalIntegrable_log_sin

def lob (t : ℝ) : ℝ := -(∫ s in 0..t, integrand s)

theorem lob_zero : lob 0 = 0 := by simp [lob]

private theorem integral_integrand (t : ℝ) :
    (∫ x in 0..t, integrand x) = t * Real.log 2 + ∫ x in 0..t, Real.log (Real.sin x) := by
  unfold integrand
  rw [intervalIntegral.integral_add (f := fun _ => Real.log 2)
    (g := fun x => Real.log (Real.sin x)) intervalIntegrable_const
    (show IntervalIntegrable (Real.log ∘ Real.sin) volume 0 t from intervalIntegrable_log_sin),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]

theorem lob_pi : lob Real.pi = 0 := by
  rw [lob, integral_integrand, integral_log_sin_zero_pi]
  ring

theorem lob_half_pi : lob (Real.pi / 2) = 0 := by
  rw [lob, integral_integrand, integral_log_sin_zero_pi_div_two]
  ring

private theorem integrand_even : Function.Even integrand := by
  intro t
  simp [integrand]

private theorem integrand_periodic : Function.Periodic integrand Real.pi := by
  intro t
  simp [integrand, Real.sin_add_pi]

theorem lob_odd : Function.Odd lob := by
  intro t
  unfold lob
  have h := intervalIntegral.integral_comp_neg integrand (a := (0:ℝ)) (b := t)
  simp only [neg_zero, show ∀ x, integrand (-x) = integrand x from integrand_even] at h
  rw [intervalIntegral.integral_symm (-t) 0, ← h, neg_neg]

theorem lob_periodic : Function.Periodic lob Real.pi := by
  intro t
  have h := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := t)
    integrand Real.pi
  simp only [show ∀ x, integrand (x + Real.pi) = integrand x from integrand_periodic, zero_add] at h
  unfold lob
  rw [← intervalIntegral.integral_add_adjacent_intervals (integrable 0 Real.pi)
    (integrable Real.pi (t + Real.pi)), ← h]
  have hp := lob_pi
  unfold lob at hp
  linarith

theorem continuous_lob : Continuous lob := by
  unfold lob
  apply Continuous.neg
  exact intervalIntegral.continuous_primitive (fun a b => integrable a b) 0

theorem hasDerivAt_lob {t : ℝ} (h : Real.sin t ≠ 0) :
    HasDerivAt lob (-integrand t) t := by
  exact (intervalIntegral.integral_hasDerivAt_right (integrable 0 t)
    ((measurable_const.add (Real.measurable_log.comp Real.continuous_sin.measurable)).stronglyMeasurable.stronglyMeasurableAtFilter) (continuousAt_const.add (Real.continuousAt_log h |>.comp
      Real.continuous_sin.continuousAt))).neg

def phase (z : ℂ) : ℝ := lob z.arg

theorem phase_neg (z : ℂ) : phase (-z) = phase z := by
  unfold phase
  rcases lt_trichotomy z.im 0 with hn | hz | hp
  · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg hn, lob_periodic]
  · rcases le_or_gt 0 z.re with hr | hr
    · rw [(Complex.arg_eq_zero_iff).2 ⟨hr, hz⟩, lob_zero]
      rcases hr.eq_or_lt with he | he
      · have he₀ : z = 0 := Complex.ext he.symm hz
        simp [he₀, lob_zero]
      · rw [Complex.arg_eq_pi_iff.mpr ⟨by simpa using neg_neg_of_pos he,
          by simp [hz]⟩, lob_pi]
    · rw [Complex.arg_eq_pi_iff.mpr ⟨hr,hz⟩, lob_pi,
        Complex.arg_eq_zero_iff.mpr ⟨by simpa using neg_nonneg.mpr hr.le,
          by simp [hz]⟩, lob_zero]
  · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos hp]
    simpa only [sub_add_cancel] using (lob_periodic (z.arg - Real.pi)).symm

theorem phase_inv (z : ℂ) : phase z⁻¹ = -phase z := by
  by_cases h : z.arg = Real.pi
  · rw [phase, Complex.arg_inv, if_pos h, phase, h, lob_pi, neg_zero]
  · rw [phase, Complex.arg_inv, if_neg h, lob_odd]
    rfl

theorem phase_of_real {z : ℂ} (h : z.im = 0) : phase z = 0 := by
  rcases le_or_gt 0 z.re with h' | h'
  · rw [phase, Complex.arg_eq_zero_iff.mpr ⟨h', h⟩, lob_zero]
  · rw [phase, Complex.arg_eq_pi_iff.mpr ⟨h', h⟩, lob_pi]

theorem continuousAt_phase {z : ℂ} (h : z ≠ 0) : ContinuousAt phase z := by
  by_cases hz : z ∈ Complex.slitPlane
  · exact continuous_lob.continuousAt.comp (Complex.continuousAt_arg hz)
  · have hn : -z ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff] at hz ⊢
      push_neg at hz
      rcases hz with ⟨hr, hi⟩
      left
      have hlt : z.re < 0 := lt_of_le_of_ne hr (fun he => h (Complex.ext he hi))
      simpa using neg_pos.mpr hlt
    have hc : ContinuousAt (fun q : ℂ => lob ((-q).arg)) z :=
      continuous_lob.continuousAt.comp ((Complex.continuousAt_arg hn).comp continuous_neg.continuousAt)
    simpa only [show (fun q : ℂ => lob ((-q).arg)) = phase from funext phase_neg] using hc

def dilog (z : ℂ) : ℝ := phase z - phase (1-z) + phase ((z-1)/z)

theorem dilog_of_real {z : ℂ} (h : z.im = 0) : dilog z = 0 := by
  have h₁ : (1-z).im = 0 := by simp [Complex.sub_im, h]
  have h₂ : ((z-1)/z).im = 0 := by simp [Complex.div_im, Complex.sub_im, h]
  simp [dilog, phase_of_real h, phase_of_real h₁, phase_of_real h₂]

theorem continuousAt_dilog {z : ℂ} (h₀ : z ≠ 0) (h₁ : z ≠ 1) :
    ContinuousAt dilog z := by
  unfold dilog
  refine ((continuousAt_phase h₀).sub ((continuousAt_phase (sub_ne_zero.mpr h₁.symm)).comp
    (continuousAt_const.sub continuousAt_id))).add ?_
  have hc : ContinuousAt (fun q : ℂ => (q-1)/q) z := by fun_prop
  have hp : ContinuousAt phase ((fun q : ℂ => (q-1)/q) z) :=
    continuousAt_phase (div_ne_zero (sub_ne_zero.mpr h₁) h₀)
  change ContinuousAt (phase ∘ (fun q : ℂ => (q-1)/q)) z
  exact ContinuousAt.comp (f := fun q : ℂ => (q-1)/q) hp hc

theorem dilog_inv {z : ℂ} (h : z ≠ 0) : dilog z⁻¹ = -dilog z := by
  unfold dilog
  rw [phase_inv]
  have h₁ : 1-z⁻¹ = (z-1)/z := by field_simp
  have h₂ : (z⁻¹-1)/z⁻¹ = 1-z := by field_simp
  rw [h₁, h₂]
  ring

theorem dilog_one_sub {z : ℂ} (h₀ : z ≠ 0) (h₁ : z ≠ 1) :
    dilog (1-z) = -dilog z := by
  unfold dilog
  have h : (1-z-1)/(1-z) = ((z-1)/z)⁻¹ := by field_simp [sub_ne_zero.mpr h₁, sub_ne_zero.mpr h₁.symm] <;> ring
  rw [h, phase_inv]
  ring_nf


private theorem lob_quarter_pi_pos : 0 < lob (Real.pi / 4) := by
  have hpi := Real.pi_pos
  have hsin (t : ℝ) (ht : t ∈ Icc (Real.pi/4) (Real.pi/2)) : 1/2 < Real.sin t := by
    have hm := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(Real.pi/2) ≤ Real.pi/4 by linarith) ht.2 ht.1
    rw [Real.sin_pi_div_four] at hm
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hpos (t : ℝ) (ht : t ∈ Icc (Real.pi/4) (Real.pi/2)) : 0 < integrand t := by
    have h := hsin t ht
    unfold integrand
    rw [← Real.log_mul (by norm_num) (by linarith : Real.sin t ≠ 0)]
    exact Real.log_pos (by linarith)
  have hc : ContinuousOn integrand (Icc (Real.pi/4) (Real.pi/2)) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    exact continuousAt_const.add
      ((Real.continuousAt_log (by linarith [hsin t ht])).comp Real.continuous_sin.continuousAt)
  have h := intervalIntegral.integral_pos (show Real.pi/4 < Real.pi/2 by linarith) hc
    (fun t ht => (hpos t ⟨ht.1.le, ht.2⟩).le)
    ⟨Real.pi/2, ⟨by linarith, le_rfl⟩, hpos _ ⟨by linarith, le_rfl⟩⟩
  have hzero := lob_half_pi
  unfold lob at hzero ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals (integrable 0 (Real.pi/4))
    (integrable (Real.pi/4) (Real.pi/2))] at hzero
  linarith

theorem dilog_I_pos : 0 < dilog Complex.I := by
  have ha : (1 + Complex.I).arg = Real.pi / 4 := by
    have hs : ((Real.sqrt 2 : ℝ) : ℂ) *
        ((Real.cos (Real.pi/4) : ℝ) + (Real.sin (Real.pi/4) : ℝ) * Complex.I) =
        1 + Complex.I := by
      apply Complex.ext <;>
        simp [Complex.mul_re, Complex.mul_im, Real.sin_pi_div_four, Real.cos_pi_div_four] <;>
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    rw [← hs]
    simpa only [← Complex.ofReal_cos, ← Complex.ofReal_sin] using
      (Complex.arg_mul_cos_add_sin_mul_I (θ := Real.pi/4) (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2))
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  have hb : (1 - Complex.I).arg = -(Real.pi/4) := by
    have e : 1 - Complex.I = starRingEnd ℂ (1 + Complex.I) := by simp [sub_eq_add_neg]
    rw [e, Complex.arg_conj, ha, if_neg (by linarith [Real.pi_pos])]
  have hc : (Complex.I - 1) / Complex.I = 1 + Complex.I := by
    apply (div_eq_iff Complex.I_ne_zero).2
    linear_combination -Complex.I_sq
  rw [dilog, hc, phase, phase, phase, ha, hb, Complex.arg_I, lob_half_pi, lob_odd]
  linarith [lob_quarter_pi_pos]

private theorem hasDerivAt_arg_comp {f : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hf : HasDerivAt f v t) (ht : (f t).im ≠ 0) :
    HasDerivAt (fun x => (f x).arg) (v / f t).im t := by
  have hlog := hf.clog_real (show f t ∈ Complex.slitPlane from Or.inr ht)
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hlog
  change HasDerivAt (fun x => (Complex.log (f x)).im) (v / f t).im t at h
  simpa only [Complex.log_im] using h

private theorem hasDerivAt_phase_comp {f : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hf : HasDerivAt f v t) (ht : (f t).im ≠ 0) :
    HasDerivAt (fun x => phase (f x))
      (-(Real.log 2 + Real.log |(f t).im| - Real.log ‖f t‖) * (v / f t).im) t := by
  have hn : f t ≠ 0 := fun h => ht (by simp [h])
  have hs : Real.sin (f t).arg ≠ 0 := by rw [Complex.sin_arg]; exact div_ne_zero ht (norm_ne_zero_iff.mpr hn)
  have h := (hasDerivAt_lob hs).comp t (hasDerivAt_arg_comp hf ht)
  unfold integrand at h
  rw [Complex.sin_arg, Real.log_div ht (norm_ne_zero_iff.mpr hn)] at h
  simp only [Real.log_abs] 
  change HasDerivAt (fun x => phase (f x)) _ t at h
  convert h using 1 <;> ring

def differential (z v : ℂ) : ℝ :=
  Real.log ‖z‖ * ((-v) / (1-z)).im - Real.log ‖1-z‖ * (v/z).im

theorem hasDerivAt_dilog_comp {f : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hf : HasDerivAt f v t) (ht : (f t).im ≠ 0) :
    HasDerivAt (fun x => dilog (f x)) (differential (f t) v) t := by
  let z := f t
  have h₀ : z ≠ 0 := fun h => ht (by change z.im = 0; simp [h])
  have h₁ : z ≠ 1 := fun h => ht (by change z.im = 0; simp [h])
  let w := (z-1)/z
  have hw : w.im = z.im / ‖z‖^2 := by
    change ((z-1)/z).im = _
    rw [Complex.div_im, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
    congr 1
    ring
  have hA := hasDerivAt_phase_comp hf ht
  have hB := hasDerivAt_phase_comp ((hasDerivAt_const t (1:ℂ)).sub hf)
    (show (1-z).im ≠ 0 by simpa [Complex.sub_im] using ht)
  have hC := hasDerivAt_phase_comp (((hf.sub (hasDerivAt_const t (1:ℂ))).div hf h₀))
    (show w.im ≠ 0 by rw [hw]; exact div_ne_zero ht (pow_ne_zero _ (norm_ne_zero_iff.mpr h₀)))
  change HasDerivAt (fun x => phase ((f x - 1) / f x))
    (-(Real.log 2 + Real.log |w.im| - Real.log ‖w‖) *
      (((v-0)*z - (z-1)*v)/z^2/w).im) t at hC
  change HasDerivAt (fun x => phase (1-f x))
    (-(Real.log 2 + Real.log |(1-z).im| - Real.log ‖1-z‖) * ((0-v)/(1-z)).im) t at hB
  have hratio : (((v-0)*z - (z-1)*v)/z^2/w) = (-v)/(1-z) - v/z := by
    dsimp [w]
    field_simp [h₀, sub_ne_zero.mpr h₁, sub_ne_zero.mpr h₁.symm] <;> ring
  have hlog : Real.log |w.im| = Real.log |z.im| - 2 * Real.log ‖z‖ := by
    rw [hw, abs_div, abs_of_nonneg (a := ‖z‖^2) (sq_nonneg _), Real.log_div (abs_ne_zero.mpr ht)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr h₀)), Real.log_pow]
    rfl
  have hnorm : Real.log ‖w‖ = Real.log ‖1-z‖ - Real.log ‖z‖ := by
    change Real.log ‖(z-1)/z‖ = _
    rw [norm_div, norm_sub_rev z 1,
      Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h₁.symm)) (norm_ne_zero_iff.mpr h₀)]
  rw [hratio, hlog, hnorm, Complex.sub_im] at hC
  rw [Complex.sub_im, Complex.one_im, zero_sub, abs_neg, zero_sub] at hB
  have h := (hA.sub hB).add hC
  change HasDerivAt (fun x => dilog (f x)) _ t at h
  convert h using 1
  change differential z v = _
  unfold differential
  ring


private def logJet (z v : ℂ) : ℝ × ℝ := (Real.log ‖z‖, (v / z).im)

private theorem logJet_mul {x y dx dy : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logJet (x * y) (dx * y + x * dy) = logJet x dx + logJet y dy := by
  apply Prod.ext
  · change Real.log ‖x*y‖ = Real.log ‖x‖ + Real.log ‖y‖
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy)]
  · change ((dx*y+x*dy)/(x*y)).im = (dx/x).im + (dy/y).im
    have h : (dx*y+x*dy)/(x*y) = dx/x + dy/y := by field_simp <;> ring
    rw [h, Complex.add_im]

private theorem logJet_div {x y dx dy : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logJet (x / y) ((dx * y - x * dy) / y ^ 2) = logJet x dx - logJet y dy := by
  apply Prod.ext
  · change Real.log ‖x/y‖ = Real.log ‖x‖ - Real.log ‖y‖
    rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy)]
  · change (((dx*y-x*dy)/y^2)/(x/y)).im = (dx/x).im - (dy/y).im
    have h : ((dx*y-x*dy)/y^2)/(x/y) = dx/x - dy/y := by field_simp <;> ring
    rw [h, Complex.sub_im]

private theorem logJet_neg (x dx : ℂ) : logJet (-x) (-dx) = logJet x dx := by
  simp [logJet]

private def wedge (x y : ℝ × ℝ) : ℝ := x.1 * y.2 - y.1 * x.2

private def cross (a b c d : ℂ) : ℂ := ((a-c)*(b-d))/((a-d)*(b-c))

private def tetraDifferential (ab ac ad bc bd cd : ℝ × ℝ) : ℝ :=
  wedge (ac + bd - (ad + bc)) (ab + cd - (ad + bc))

private theorem differential_five (ab ac ad ae bc bd be cd ce de : ℝ × ℝ) :
    tetraDifferential bc bd be cd ce de - tetraDifferential ac ad ae cd ce de +
      tetraDifferential ab ad ae bd be de - tetraDifferential ab ac ae bc be ce +
      tetraDifferential ab ac ad bc bd cd = 0 := by
  simp [tetraDifferential, wedge]
  ring

private theorem cross_complement {a b c d : ℂ} (had : a ≠ d) (hbc : b ≠ c) :
    1 - cross a b c d = -((a-b)*(c-d))/((a-d)*(b-c)) := by
  unfold cross
  field_simp [sub_ne_zero.mpr had, sub_ne_zero.mpr hbc]
  <;> ring

private theorem cross_ne_zero {a b c d : ℂ} (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) : cross a b c d ≠ 0 :=
  div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hac) (sub_ne_zero.mpr hbd))
    (mul_ne_zero (sub_ne_zero.mpr had) (sub_ne_zero.mpr hbc))

private theorem cross_ne_one {a b c d : ℂ} (hab : a ≠ b) (had : a ≠ d)
    (hbc : b ≠ c) (hcd : c ≠ d) : cross a b c d ≠ 1 := by
  intro h
  have he := cross_complement had hbc
  rw [h, sub_self] at he
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hcd)))
    (mul_ne_zero (sub_ne_zero.mpr had) (sub_ne_zero.mpr hbc)) he.symm

private theorem hasDerivAt_dilog_on_real {f : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hf : HasDerivAt f v t) (hr : ∀ᶠ x in 𝓝 t, (f x).im = 0) :
    HasDerivAt (fun x => dilog (f x)) (differential (f t) v) t := by
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hv : v.im = 0 := him.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hr)
  have ht : (f t).im = 0 := hr.self_of_nhds
  have hd : differential (f t) v = 0 := by
    unfold differential
    simp [Complex.div_im, Complex.neg_im, Complex.sub_im, hv, ht]
  rw [hd]
  exact (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq (hr.mono fun _ hx => dilog_of_real hx)

private theorem hasDerivAt_cross_dilog {a b c d : ℝ → ℂ} {da db dc dd : ℂ} {t : ℝ}
    (ha : HasDerivAt a da t) (hb : HasDerivAt b db t)
    (hc : HasDerivAt c dc t) (hd : HasDerivAt d dd t)
    (hab : a t ≠ b t) (hac : a t ≠ c t) (had : a t ≠ d t)
    (hbc : b t ≠ c t) (hbd : b t ≠ d t) (hcd : c t ≠ d t)
    (him : (cross (a t) (b t) (c t) (d t)).im ≠ 0 ∨
      ∀ᶠ x in 𝓝 t, (cross (a x) (b x) (c x) (d x)).im = 0) :
    HasDerivAt (fun x => dilog (cross (a x) (b x) (c x) (d x)))
      (tetraDifferential (logJet (a t-b t) (da-db)) (logJet (a t-c t) (da-dc))
        (logJet (a t-d t) (da-dd)) (logJet (b t-c t) (db-dc))
        (logJet (b t-d t) (db-dd)) (logJet (c t-d t) (dc-dd))) t := by
  let u := fun x => (a x-c x)*(b x-d x)
  let v := fun x => (a x-d x)*(b x-c x)
  let w := fun x => -((a x-b x)*(c x-d x))
  let du := (da-dc)*(b t-d t) + (a t-c t)*(db-dd)
  let dv := (da-dd)*(b t-c t) + (a t-d t)*(db-dc)
  let dw := -((da-db)*(c t-d t) + (a t-b t)*(dc-dd))
  have hu : HasDerivAt u du t := (ha.sub hc).mul (hb.sub hd)
  have hv : HasDerivAt v dv t := (ha.sub hd).mul (hb.sub hc)
  have hw : HasDerivAt w dw t := ((ha.sub hb).mul (hc.sub hd)).neg
  have hn : v t ≠ 0 := mul_ne_zero (sub_ne_zero.mpr had) (sub_ne_zero.mpr hbc)
  let p := (du * v t - u t * dv) / v t ^ 2
  let q := (dw * v t - w t * dv) / v t ^ 2
  have hp : HasDerivAt (fun x => cross (a x) (b x) (c x) (d x)) p t := hu.div hv hn
  have hq : HasDerivAt (fun x => w x / v x) q t := hw.div hv hn
  have he : (fun x => 1 - cross (a x) (b x) (c x) (d x)) =ᶠ[𝓝 t] (fun x => w x / v x) := by
    filter_upwards [(ha.continuousAt.sub hd.continuousAt).eventually_ne (sub_ne_zero.mpr had),
      (hb.continuousAt.sub hc.continuousAt).eventually_ne (sub_ne_zero.mpr hbc)] with x hx hy
    exact cross_complement (sub_ne_zero.mp hx) (sub_ne_zero.mp hy)
  have hpq : -p = q := by
    have hp' := ((hasDerivAt_const t (1:ℂ)).sub hp).congr_of_eventuallyEq he.symm
    simpa only [zero_sub] using hp'.unique hq
  have hD : HasDerivAt (fun x => dilog (cross (a x) (b x) (c x) (d x)))
      (differential (cross (a t) (b t) (c t) (d t)) p) t := by
    rcases him with hx | hx
    · exact hasDerivAt_dilog_comp (f := fun x => cross (a x) (b x) (c x) (d x)) hp hx
    · exact hasDerivAt_dilog_on_real (f := fun x => cross (a x) (b x) (c x) (d x)) hp hx
  have hde : differential (cross (a t) (b t) (c t) (d t)) p =
      wedge (logJet (u t/v t) p) (logJet (w t/v t) q) := by
    change differential (cross (a t) (b t) (c t) (d t)) p =
      wedge (logJet (cross (a t) (b t) (c t) (d t)) p) (logJet (w t/v t) q)
    rw [← cross_complement had hbc, ← hpq]
    rfl
  rw [hde] at hD
  have hu₀ : u t ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hac) (sub_ne_zero.mpr hbd)
  have hw₀ : w t ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hcd))
  dsimp only [p,q] at hD
  rw [logJet_div hu₀ hn, logJet_div hw₀ hn] at hD
  dsimp only [u,v,w,du,dv,dw] at hD
  rw [logJet_neg, logJet_mul (sub_ne_zero.mpr hac) (sub_ne_zero.mpr hbd),
    logJet_mul (sub_ne_zero.mpr had) (sub_ne_zero.mpr hbc),
    logJet_mul (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hcd)] at hD
  exact hD


private theorem eq_of_hasDerivAt_zero_off_finset (f : ℝ → ℝ) (s : Finset ℝ) :
    ∀ a b, a ≤ b → ContinuousOn f (Icc a b) →
      (∀ x ∈ Ioo a b, x ∉ s → HasDerivAt f 0 x) → f b = f a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro a b hab hc hd
    rcases hab.eq_or_lt with rfl | hab
    · rfl
    obtain ⟨x, hx, hval⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hab hc
      (fun x hx => hd x hx (Finset.notMem_empty x))
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hval.symm).resolve_right (sub_ne_zero.mpr hab.ne'))
  | @insert c s hcs ih =>
    intro a b hab hc hd
    by_cases h : c ∈ Ioo a b
    · have h₁ := ih a c h.1.le (hc.mono (Icc_subset_Icc_right h.2.le)) fun x hx hs =>
        hd x ⟨hx.1, hx.2.trans h.2⟩ (by simp [hx.2.ne, hs])
      have h₂ := ih c b h.2.le (hc.mono (Icc_subset_Icc_left h.1.le)) fun x hx hs =>
        hd x ⟨h.1.trans hx.1, hx.2⟩ (by simp [hx.1.ne', hs])
      exact h₂.trans h₁
    · apply ih a b hab hc
      intro x hx hs
      exact hd x hx (by have hne : x ≠ c := fun e => h (e ▸ hx); simp [hne, hs])

private def vertical (z : ℂ) (t : ℝ) : ℂ := (z.re : ℂ) + ((t*z.im : ℝ) : ℂ) * Complex.I

private theorem vertical_re (z : ℂ) (t : ℝ) : (vertical z t).re = z.re := by
  simp [vertical, Complex.mul_re]

private theorem vertical_im (z : ℂ) (t : ℝ) : (vertical z t).im = t*z.im := by
  simp [vertical, Complex.mul_im]

private theorem vertical_one (z : ℂ) : vertical z 1 = z := by
  exact Complex.ext (vertical_re z 1) (by simp [vertical_im])

private theorem hasDerivAt_vertical (z : ℂ) (t : ℝ) :
    HasDerivAt (vertical z) ((z.im : ℂ) * Complex.I) t := by
  have h₁ : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t)
  have hh := ((h₁.mul_const (z.im : ℂ)).mul_const Complex.I).const_add (z.re : ℂ)
  change HasDerivAt (fun q : ℝ => (z.re : ℂ) + ((q * z.im : ℝ) : ℂ) * Complex.I) _ t
  simpa only [Complex.ofReal_mul, one_mul] using hh

private def verticalCross (a b c d : ℂ) (t : ℝ) : ℂ :=
  cross (vertical a t) (vertical b t) (vertical c t) (vertical d t)

private theorem verticalCross_continuous (a b c d : ℂ) (had : a.re ≠ d.re)
    (hbc : b.re ≠ c.re) : Continuous (verticalCross a b c d) := by
  unfold verticalCross cross
  refine Continuous.div (by unfold vertical; fun_prop) (by unfold vertical; fun_prop) fun t =>
    mul_ne_zero (sub_ne_zero.mpr (fun h => had (by simpa only [vertical_re] using congrArg Complex.re h)))
      (sub_ne_zero.mpr (fun h => hbc (by simpa only [vertical_re] using congrArg Complex.re h)))

private theorem verticalCross_real_off_finite (a b c d : ℂ)
    (had : a.re ≠ d.re) (hbc : b.re ≠ c.re) :
    ∃ s : Finset ℝ, ∀ t ∉ s, (verticalCross a b c d t).im ≠ 0 ∨
      ∀ᶠ x in 𝓝 t, (verticalCross a b c d x).im = 0 := by
  classical
  let L (x y : ℂ) : ℝ[X] := Polynomial.C (x.re-y.re)
  let M (x y : ℂ) : ℝ[X] := Polynomial.X * Polynomial.C (x.im-y.im)
  let reProd (p q r s : ℂ) := L p q * L r s - M p q * M r s
  let imProd (p q r s : ℂ) := L p q * M r s + M p q * L r s
  let P := imProd a c b d * reProd a d b c - reProd a c b d * imProd a d b c
  have he (t : ℝ) : (verticalCross a b c d t).im = P.eval t /
      Complex.normSq ((vertical a t - vertical d t) * (vertical b t - vertical c t)) := by
    simp [verticalCross, cross, Complex.div_im, Complex.mul_im, Complex.mul_re,
      Complex.sub_im, Complex.sub_re, vertical_re, vertical_im, P, reProd, imProd, L, M]
    ring
  by_cases hP : P = 0
  · refine ⟨∅, fun t _ => Or.inr (Eventually.of_forall fun x => ?_)⟩
    simp [he, hP]
  · refine ⟨P.roots.toFinset, fun t ht => Or.inl ?_⟩
    rw [he]
    have ht' : P.eval t ≠ 0 := fun h => ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).2 h))
    refine div_ne_zero ht' (fun h => ?_)
    have hn := Complex.normSq_eq_zero.mp h
    exact (mul_ne_zero (sub_ne_zero.mpr (fun e => had (by simpa only [vertical_re] using congrArg Complex.re e)))
      (sub_ne_zero.mpr (fun e => hbc (by simpa only [vertical_re] using congrArg Complex.re e)))) hn


private def five (x : Fin 5 → ℂ) : ℝ :=
  dilog (cross (x 1) (x 2) (x 3) (x 4)) - dilog (cross (x 0) (x 2) (x 3) (x 4)) +
    dilog (cross (x 0) (x 1) (x 3) (x 4)) - dilog (cross (x 0) (x 1) (x 2) (x 4)) +
    dilog (cross (x 0) (x 1) (x 2) (x 3))

private theorem five_of_real_injective (x : Fin 5 → ℂ) (hx : Function.Injective (Complex.re ∘ x)) :
    five x = 0 := by
  let f : ℝ → ℝ := fun t => five (fun j => vertical (x j) t)
  have hn (i j : Fin 5) (hij : i ≠ j) : (x i).re ≠ (x j).re := fun h => hij (hx h)
  have hnt (i j : Fin 5) (hij : i ≠ j) (t : ℝ) : vertical (x i) t ≠ vertical (x j) t :=
    fun he => hn i j hij (by simpa only [vertical_re] using congrArg Complex.re he)
  have hc (i j k l : Fin 5)
      (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
      (hjl : j ≠ l) (hkl : k ≠ l) :
      Continuous (fun t => dilog (verticalCross (x i) (x j) (x k) (x l) t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have ha := cross_ne_zero (hnt i k hik t) (hnt i l hil t) (hnt j k hjk t) (hnt j l hjl t)
    have hb := cross_ne_one (hnt i j hij t) (hnt i l hil t) (hnt j k hjk t) (hnt k l hkl t)
    exact ContinuousAt.comp (f := verticalCross (x i) (x j) (x k) (x l)) (continuousAt_dilog ha hb)
      (verticalCross_continuous (x i) (x j) (x k) (x l) (hn i l hil) (hn j k hjk)).continuousAt
  have hcont : Continuous f := by
    have h₀ := hc 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₁ := hc 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₂ := hc 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₃ := hc 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₄ := hc 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact (((h₀.sub h₁).add h₂).sub h₃).add h₄
  have hs (i j k l : Fin 5) (hil : i ≠ l) (hjk : j ≠ k) :=
    verticalCross_real_off_finite (x i) (x j) (x k) (x l) (hn i l hil) (hn j k hjk)
  obtain ⟨s₀, hs₀⟩ := hs 1 2 3 4 (by decide) (by decide)
  obtain ⟨s₁, hs₁⟩ := hs 0 2 3 4 (by decide) (by decide)
  obtain ⟨s₂, hs₂⟩ := hs 0 1 3 4 (by decide) (by decide)
  obtain ⟨s₃, hs₃⟩ := hs 0 1 2 4 (by decide) (by decide)
  obtain ⟨s₄, hs₄⟩ := hs 0 1 2 3 (by decide) (by decide)
  let S := s₀ ∪ s₁ ∪ s₂ ∪ s₃ ∪ s₄
  have hconst : f 1 = f 0 := by
    apply eq_of_hasDerivAt_zero_off_finset f S 0 1 zero_le_one hcont.continuousOn
    intro t _ ht
    simp only [S, Finset.mem_union, not_or] at ht
    let V (i : Fin 5) : ℂ := ((x i).im : ℂ) * Complex.I
    let W (i j : Fin 5) := logJet (vertical (x i) t - vertical (x j) t) (V i - V j)
    have hd (i j k l : Fin 5)
        (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
        (hjl : j ≠ l) (hkl : k ≠ l)
        (h : (verticalCross (x i) (x j) (x k) (x l) t).im ≠ 0 ∨
          ∀ᶠ y in 𝓝 t, (verticalCross (x i) (x j) (x k) (x l) y).im = 0) :
        HasDerivAt (fun y => dilog (verticalCross (x i) (x j) (x k) (x l) y))
          (tetraDifferential (W i j) (W i k) (W i l) (W j k) (W j l) (W k l)) t :=
      hasDerivAt_cross_dilog (hasDerivAt_vertical (x i) t) (hasDerivAt_vertical (x j) t)
        (hasDerivAt_vertical (x k) t) (hasDerivAt_vertical (x l) t)
        (hnt i j hij t) (hnt i k hik t) (hnt i l hil t) (hnt j k hjk t) (hnt j l hjl t)
        (hnt k l hkl t) h
    have h₀ := hd 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (hs₀ t ht.1.1.1.1)
    have h₁ := hd 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (hs₁ t ht.1.1.1.2)
    have h₂ := hd 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (hs₂ t ht.1.1.2)
    have h₃ := hd 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (hs₃ t ht.1.2)
    have h₄ := hd 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (hs₄ t ht.2)
    have hsum := (((h₀.sub h₁).add h₂).sub h₃).add h₄
    rw [differential_five] at hsum
    exact hsum
  have hzero (a b c d : ℂ) : dilog (verticalCross a b c d 0) = 0 := by
    apply dilog_of_real
    simp [verticalCross, cross, vertical_im, Complex.div_im, Complex.mul_im, Complex.sub_im]
  have hc₀ : f 0 = 0 := by
    change dilog (verticalCross (x 1) (x 2) (x 3) (x 4) 0) -
      dilog (verticalCross (x 0) (x 2) (x 3) (x 4) 0) +
      dilog (verticalCross (x 0) (x 1) (x 3) (x 4) 0) -
      dilog (verticalCross (x 0) (x 1) (x 2) (x 4) 0) +
      dilog (verticalCross (x 0) (x 1) (x 2) (x 3) 0) = 0
    simp [hzero]
  simpa only [f, five, vertical_one] using hconst.trans hc₀

private theorem cross_mul (r a b c d : ℂ) (hr : r ≠ 0) :
    cross (r*a) (r*b) (r*c) (r*d) = cross a b c d := by
  simp only [cross, ← mul_sub, mul_mul_mul_comm r _ r]
  exact mul_div_mul_left _ _ (mul_ne_zero hr hr)

theorem five_injective (x : Fin 5 → ℂ) (hx : Function.Injective x) : five x = 0 := by
  classical
  let bad := Finset.univ.image fun p : Fin 5 × Fin 5 =>
    ((x p.1).re - (x p.2).re) / ((x p.1).im - (x p.2).im)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  let r : ℂ := 1 + (t : ℂ) * Complex.I
  have hr : r ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    norm_num [r, Complex.mul_re] at he
  have hInj : Function.Injective (Complex.re ∘ fun i => r * x i) := by
    intro i j h
    change (r * x i).re = (r * x j).re at h
    simp [r, Complex.mul_re, Complex.mul_im] at h
    have h' : (x i).re - (x j).re = t * ((x i).im - (x j).im) := by linear_combination h
    by_cases hz : (x i).im - (x j).im = 0
    · apply hx
      apply Complex.ext
      · apply sub_eq_zero.mp
        simpa [hz] using h'
      · exact sub_eq_zero.mp hz
    · exfalso
      apply ht
      apply Finset.mem_image.mpr
      exact ⟨(i,j), Finset.mem_univ _, (div_eq_iff hz).2 (by simpa [mul_comm] using h')⟩
  simpa only [five, cross_mul _ _ _ _ _ hr] using five_of_real_injective (fun i => r * x i) hInj


private def distinct (a b c d : ℂ) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

private noncomputable def affTet (a b c d : ℂ) : ℝ :=
  open Classical in if distinct a b c d then dilog (cross a b c d) else 0

private theorem affTet_swap₀ (a b c d : ℂ) : affTet b a c d = -affTet a b c d := by
  classical
  have h : distinct b a c d ↔ distinct a b c d := by
    simp only [distinct, ne_comm (a := b) (b := a)]
    tauto
  unfold affTet
  rw [h]
  split_ifs with hp
  · obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hp
    have he : cross b a c d = (cross a b c d)⁻¹ := by simp only [cross, inv_div]; ac_rfl
    rw [he, dilog_inv (cross_ne_zero hac had hbc hbd)]
  · simp

private theorem affTet_swap₁ (a b c d : ℂ) : affTet a c b d = -affTet a b c d := by
  classical
  have h : distinct a c b d ↔ distinct a b c d := by
    simp only [distinct, ne_comm (a := c) (b := b)]
    tauto
  unfold affTet
  rw [h]
  split_ifs with hp
  · obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hp
    have he : cross a c b d = 1 - cross a b c d := by
      rw [cross_complement had hbc]
      unfold cross
      rw [show c-b = -(b-c) by ring, mul_neg, div_neg, neg_div]
    rw [he, dilog_one_sub (cross_ne_zero hac had hbc hbd) (cross_ne_one hab had hbc hcd)]
  · simp

private theorem affTet_swap₂ (a b c d : ℂ) : affTet a b d c = -affTet a b c d := by
  classical
  have h : distinct a b d c ↔ distinct a b c d := by
    simp only [distinct, ne_comm (a := d) (b := c)]
    tauto
  unfold affTet
  rw [h]
  split_ifs with hp
  · obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hp
    have he : cross a b d c = (cross a b c d)⁻¹ := by simp only [cross, inv_div]
    rw [he, dilog_inv (cross_ne_zero hac had hbc hbd)]
  · simp

private theorem affTet_five (a b c d e : ℂ) :
    affTet b c d e - affTet a c d e + affTet a b d e - affTet a b c e + affTet a b c d = 0 := by
  by_cases hab : a = b
  · subst b
    simp [affTet, distinct]
  by_cases hac : a = c
  · subst c
    rw [affTet_swap₀ a b d e]
    simp [affTet, distinct]
  by_cases had : a = d
  · subst d
    rw [affTet_swap₁ b a c e, affTet_swap₀ a b c e]
    simp [affTet, distinct]
  by_cases hae : a = e
  · subst e
    rw [affTet_swap₂ b c a d, affTet_swap₁ b a c d, affTet_swap₀ a b c d]
    simp [affTet, distinct]
  by_cases hbc : b = c
  · subst c
    simp [affTet, distinct]
  by_cases hbd : b = d
  · subst d
    rw [affTet_swap₁ a b c e]
    simp [affTet, distinct]
  by_cases hbe : b = e
  · subst e
    rw [affTet_swap₂ a c b d, affTet_swap₁ a b c d]
    simp [affTet, distinct]
  by_cases hcd : c = d
  · subst d
    simp [affTet, distinct]
  by_cases hce : c = e
  · subst e
    rw [affTet_swap₂ a b c d]
    simp [affTet, distinct]
  by_cases hde : d = e
  · subst e
    simp [affTet, distinct]
  have hi : Function.Injective (![a,b,c,d,e] : Fin 5 → ℂ) := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [Ne.symm, Matrix.cons_val_zero, Matrix.cons_val_succ]
  simpa [affTet, distinct, five, hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde] using
    five_injective ![a,b,c,d,e] hi

def det (a b : ℂ × ℂ) : ℂ := a.1*b.2 - a.2*b.1

def allDetNe (a b c d : ℂ × ℂ) : Prop :=
  det a b ≠ 0 ∧ det a c ≠ 0 ∧ det a d ≠ 0 ∧ det b c ≠ 0 ∧ det b d ≠ 0 ∧ det c d ≠ 0

noncomputable def tetraVolume (a b c d : ℂ × ℂ) : ℝ :=
  open Classical in if allDetNe a b c d then
    dilog (det a c * det b d / (det a d * det b c))
  else 0

private def chartDen (t : ℂ) (a : ℂ × ℂ) : ℂ := a.2 + t * a.1

private def chart (t : ℂ) (a : ℂ × ℂ) := a.1 / chartDen t a

private theorem chart_sub (t : ℂ) (a b : ℂ × ℂ) (ha : chartDen t a ≠ 0) (hb : chartDen t b ≠ 0) :
    chart t a - chart t b = det a b / (chartDen t a * chartDen t b) := by
  unfold chart
  field_simp
  unfold det chartDen
  ring

private theorem tetraVolume_chart (t : ℂ) (a b c d : ℂ × ℂ) (ha : chartDen t a ≠ 0)
    (hb : chartDen t b ≠ 0) (hc : chartDen t c ≠ 0) (hd : chartDen t d ≠ 0) :
    tetraVolume a b c d = affTet (chart t a) (chart t b) (chart t c) (chart t d) := by
  have hx (u v : ℂ × ℂ) (hu : chartDen t u ≠ 0) (hv : chartDen t v ≠ 0) :
      chart t u ≠ chart t v ↔ det u v ≠ 0 := by
    rw [← sub_ne_zero, chart_sub t u v hu hv]
    simp [div_eq_zero_iff, hu, hv]
  have H : distinct (chart t a) (chart t b) (chart t c) (chart t d) ↔ allDetNe a b c d := by
    simp only [distinct, allDetNe, hx a b ha hb, hx a c ha hc, hx a d ha hd,
      hx b c hb hc, hx b d hb hd, hx c d hc hd]
  by_cases h : allDetNe a b c d
  · rw [tetraVolume, affTet, if_pos h, if_pos (H.mpr h)]
    congr 1
    obtain ⟨_, hac, had, hbc, hbd, _⟩ := h
    unfold cross
    rw [chart_sub t a c ha hc, chart_sub t b d hb hd, chart_sub t a d ha hd, chart_sub t b c hb hc]
    field_simp
    <;> ring
  · rw [tetraVolume, affTet, if_neg h, if_neg (fun h' => h (H.mp h'))]

theorem tetraVolume_five (a b c d e : ℂ × ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) :
    tetraVolume b c d e - tetraVolume a c d e + tetraVolume a b d e -
      tetraVolume a b c e + tetraVolume a b c d = 0 := by
  classical
  let forbidden : Finset ℂ := {(-a.2/a.1), (-b.2/b.1), (-c.2/c.1), (-d.2/d.1), (-e.2/e.1)}
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset forbidden
  have H (v : ℂ × ℂ) (hv : v ≠ 0) (hs : -v.2/v.1 ∈ forbidden) : chartDen t v ≠ 0 := by
    by_cases h : v.1 = 0
    · intro h'
      have h₂ : v.2 = 0 := by simpa [chartDen,h] using h'
      exact hv (Prod.ext h h₂)
    · intro heq
      apply ht
      convert hs using 1
      apply (eq_div_iff h).mpr
      unfold chartDen at heq
      linear_combination heq
  have ha' := H a ha (by simp [forbidden])
  have hb' := H b hb (by simp [forbidden])
  have hc' := H c hc (by simp [forbidden])
  have hd' := H d hd (by simp [forbidden])
  have he' := H e he (by simp [forbidden])
  rw [tetraVolume_chart t b c d e hb' hc' hd' he', tetraVolume_chart t a c d e ha' hc' hd' he',
    tetraVolume_chart t a b d e ha' hb' hd' he', tetraVolume_chart t a b c e ha' hb' hc' he',
    tetraVolume_chart t a b c d ha' hb' hc' hd']
  exact affTet_five _ _ _ _ _

end GaussianVolume

namespace GaussianVolume

open scoped Matrix

def scale (r : ℂ) (a : ℂ × ℂ) : ℂ × ℂ := (r*a.1,r*a.2)

theorem det_scale (r s : ℂ) (a b : ℂ × ℂ) : det (scale r a) (scale s b) = (r*s)*det a b := by
  unfold det scale
  dsimp
  ring

theorem tetraVolume_scale (a b c d : ℂ × ℂ) (p q r s : ℂ)
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) :
    tetraVolume (scale p a) (scale q b) (scale r c) (scale s d) = tetraVolume a b c d := by
  have H : allDetNe (scale p a) (scale q b) (scale r c) (scale s d) ↔ allDetNe a b c d := by
    simp [allDetNe, det_scale, mul_ne_zero_iff, hp, hq, hr, hs]
  by_cases h : allDetNe a b c d
  · rw [tetraVolume, tetraVolume, if_pos h, if_pos (H.mpr h)]
    congr 1
    simp only [det_scale]
    rw [show (p*r*det a c)*(q*s*det b d) = (p*q*r*s)*(det a c * det b d) by ring,
      show (p*s*det a d)*(q*r*det b c) = (p*q*r*s)*(det a d * det b c) by ring]
    exact mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero hp hq) hr) hs)
  · rw [tetraVolume, tetraVolume, if_neg h, if_neg (fun h' => h (H.mp h'))]

variable {F : Type*} [Field F]

abbrev MatGroup (F : Type*) [Field F] := Matrix.GeneralLinearGroup (Fin 2) F

def col (e : F →+* ℂ) (g : MatGroup F) : ℂ × ℂ := (e (g.val 0 0), e (g.val 1 0))

theorem col_ne_zero (e : F →+* ℂ) (g : MatGroup F) : col e g ≠ 0 := by
  intro h
  have h₀ : g.val 0 0 = 0 := e.injective (by simpa [col] using congrArg Prod.fst h)
  have h₁ : g.val 1 0 = 0 := e.injective (by simpa [col] using congrArg Prod.snd h)
  have hd := Matrix.GeneralLinearGroup.det_ne_zero g
  exact hd (by simp [Matrix.det_fin_two, h₀, h₁])

theorem mul_col_det (e : F →+* ℂ) (g a b : MatGroup F) :
    det (col e (g*a)) (col e (g*b)) = e g.val.det * det (col e a) (col e b) := by
  simp only [col, det, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul,
    Matrix.det_fin_two, map_sub]
  ring

def matrixVolume (e : F →+* ℂ) (a b c d : MatGroup F) : ℝ :=
  tetraVolume (col e a) (col e b) (col e c) (col e d)

set_option maxHeartbeats 1800000 in
theorem matrixVolume_leftInvariant (e : F →+* ℂ) (g a b c d : MatGroup F) :
    matrixVolume e (g*a) (g*b) (g*c) (g*d) = matrixVolume e a b c d := by
  have hg : e g.val.det ≠ 0 := (map_ne_zero e).2 (Matrix.GeneralLinearGroup.det_ne_zero g)
  unfold matrixVolume
  have H : allDetNe (col e (g*a)) (col e (g*b)) (col e (g*c)) (col e (g*d)) ↔
      allDetNe (col e a) (col e b) (col e c) (col e d) := by
    simp [allDetNe, mul_col_det, mul_ne_zero_iff, hg]
  by_cases h : allDetNe (col e a) (col e b) (col e c) (col e d)
  · rw [tetraVolume, tetraVolume, if_pos h, if_pos (H.mpr h)]
    congr 1
    simp only [mul_col_det]
    generalize e g.val.det = k at hg ⊢
    have H' (x y : ℂ) : (k*x)*(k*y) = (k*k)*(x*y) := mul_mul_mul_comm k x k y
    rw [H', H']
    exact mul_div_mul_left _ _ (mul_ne_zero hg hg)
  · rw [tetraVolume, tetraVolume, if_neg h, if_neg (fun h' => h (H.mp h'))]

theorem matrixVolume_cocycle (e : F →+* ℂ) (a b c d h : MatGroup F) :
    matrixVolume e b c d h - matrixVolume e a c d h + matrixVolume e a b d h -
      matrixVolume e a b c h + matrixVolume e a b c d = 0 :=
  tetraVolume_five _ _ _ _ _ (col_ne_zero e _) (col_ne_zero e _) (col_ne_zero e _)
    (col_ne_zero e _) (col_ne_zero e _)

theorem tetraVolume_repeated (a b c : ℂ × ℂ) : tetraVolume a b b c = 0 := by
  simp [tetraVolume, allDetNe, det, mul_comm b.1 b.2]

theorem matrixVolume_upper (e : F →+* ℂ) (a b c d : MatGroup F)
    (ha : a.val 1 0 = 0) (hb : b.val 1 0 = 0) : matrixVolume e a b c d = 0 := by
  simp [matrixVolume, tetraVolume, allDetNe, det, col, ha, hb]

end GaussianVolume

end
end VolumeAnalysis

namespace OctahedronFaces

open GaussianVolume
open scoped Matrix

private noncomputable abbrev complexPlace : GaussFrac.{u} →+* ℂ :=
  ULift.ringEquiv.toRingHom.comp gaussFracComplex.{u}

private theorem complexPlace_inclusion (x : GaussianInt) :
    complexPlace.{u} (gaussInclusion.{u} x) = GaussianInt.toComplex x := by
  change (gaussFracComplex.{u}.comp (algebraMap Gauss.{u} GaussFrac.{u}) (liftGaussian x)).down = _
  rw [gaussFracComplex_comp]
  rfl

private def complexRep (v : Vertex) : ℂ × ℂ :=
  (GaussianInt.toComplex (representative v 0), GaussianInt.toComplex (representative v 1))

private theorem complexRep_det (a b : Vertex) :
    det (complexRep a) (complexRep b) = GaussianInt.toComplex (projectiveDet a b) := by
  simp only [det, complexRep, projectiveDet, map_sub, map_mul]

private theorem projectiveDet_eq_zero (a b : Vertex) : projectiveDet a b = 0 ↔ a = b := by
  revert a b
  decide

private theorem complex_gauss_ne_zero (a : GaussianInt) :
    GaussianInt.toComplex a ≠ 0 ↔ a ≠ 0 := by
  exact not_congr (GaussianInt.toComplex_eq_zero (x := a))

private theorem complexRep_allDetNe (a b c d : Vertex) :
    allDetNe (complexRep a) (complexRep b) (complexRep c) (complexRep d) ↔ allDistinct a b c d := by
  have h (x y : Vertex) : projectiveDet x y ≠ 0 ↔ x ≠ y := not_congr (projectiveDet_eq_zero x y)
  simp only [allDetNe, complexRep_det, complex_gauss_ne_zero, h, allDistinct]

private theorem col_identity : col complexPlace.{u} 1 = complexRep 0 := by
  have h₀ : representative 0 0 = 1 := rfl
  have h₁ : representative 0 1 = 0 := rfl
  simp [col, complexRep, h₀, h₁, Matrix.one_apply]

private theorem col_edge (e : TruncatedVertex) (h : (basisMatrix e).det.norm = 1) (i : DistIndex) :
    col complexPlace.{u} (Matrix.GeneralLinearGroup.map gaussInclusion.{u} (edgeDist e i)) =
      scale (GaussianInt.toComplex (gaussianUnit i.2.1)) (complexRep e.1) := by
  apply Prod.ext <;>
    simp only [col, scale, complexRep, Matrix.GeneralLinearGroup.map_apply,
      complexPlace_inclusion, edgeDist_first_column e h i, map_mul]

private theorem complex_unit_ne (i : Fin 4) : GaussianInt.toComplex (gaussianUnit i) ≠ 0 :=
  (complex_gauss_ne_zero _).2 (gaussianUnit_ne_zero i)

private def signedOrbit (a b c d : Vertex) : Prop :=
  let N := crossNum a b c d
  let D := crossDen a b c d
  if 0 < (N * star D).im then
    N = (⟨0,1⟩ : GaussianInt)*D ∨ N = (⟨1,1⟩ : GaussianInt)*D ∨ 2*N = (⟨1,1⟩ : GaussianInt)*D
  else
    N = (⟨0,-1⟩ : GaussianInt)*D ∨ N = (⟨1,-1⟩ : GaussianInt)*D ∨ 2*N = (⟨1,-1⟩ : GaussianInt)*D

private instance (a b c d : Vertex) : Decidable (signedOrbit a b c d) := by
  unfold signedOrbit
  infer_instance

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 4096 in
private theorem hexagon_signedOrbit (f : Fin 8) (j k : Fin 6) :
    allDistinct 0 (hexagon f 0).1 (hexagon f j).1 (hexagon f k).1 →
    signedOrbit 0 (hexagon f 0).1 (hexagon f j).1 (hexagon f k).1 := by
  revert f j k
  decide

private theorem dilog_neg_I : dilog (-Complex.I) = -dilog Complex.I := by
  have h : Complex.I⁻¹ = -Complex.I := by
    rw [← one_div, div_eq_iff Complex.I_ne_zero]
    linear_combination Complex.I_sq
  rw [← h, dilog_inv Complex.I_ne_zero]

private theorem dilog_one_pm_I :
    dilog (1 + Complex.I) = dilog Complex.I ∧ dilog (1 - Complex.I) = -dilog Complex.I := by
  have hn : (-Complex.I : ℂ) ≠ 1 := by
    intro h
    have hi := congrArg Complex.im h
    norm_num at hi
  have hp : Complex.I ≠ 1 := by
    intro h
    have hi := congrArg Complex.im h
    norm_num at hi
  constructor
  · simpa [sub_eq_add_neg, dilog_neg_I] using dilog_one_sub (neg_ne_zero.mpr Complex.I_ne_zero) hn
  · exact dilog_one_sub Complex.I_ne_zero hp

private theorem dilog_half_pm_I :
    dilog ((1 + Complex.I)/2) = dilog Complex.I ∧ dilog ((1 - Complex.I)/2) = -dilog Complex.I := by
  have hm : (1 - Complex.I : ℂ) ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    norm_num [Complex.sub_re] at he
  have hp : (1 + Complex.I : ℂ) ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    norm_num [Complex.add_re] at he
  have h₁ : (1-Complex.I)⁻¹ = (1+Complex.I)/2 := by
    rw [← one_div, div_eq_div_iff hm (by norm_num : (2 : ℂ) ≠ 0)]
    linear_combination Complex.I_sq
  have h₂ : (1+Complex.I)⁻¹ = (1-Complex.I)/2 := by
    rw [← one_div, div_eq_div_iff hp (by norm_num : (2 : ℂ) ≠ 0)]
    linear_combination Complex.I_sq
  constructor
  · rw [← h₁, dilog_inv hm, dilog_one_pm_I.2, neg_neg]
  · rw [← h₂, dilog_inv hp, dilog_one_pm_I.1]

private theorem complex_div_of_mul (N D q : GaussianInt) (hd : D ≠ 0) (h : N = q * D) :
    GaussianInt.toComplex N / GaussianInt.toComplex D = GaussianInt.toComplex q :=
  (div_eq_iff ((complex_gauss_ne_zero _).2 hd)).2 (by rw [h, map_mul])

private theorem complex_div_of_half (N D q : GaussianInt) (hd : D ≠ 0) (h : 2 * N = q * D) :
    GaussianInt.toComplex N / GaussianInt.toComplex D = GaussianInt.toComplex q / 2 := by
  have hh := congrArg GaussianInt.toComplex h
  simp only [map_mul, map_ofNat] at hh
  apply (div_eq_iff ((complex_gauss_ne_zero _).2 hd)).2
  linear_combination hh / 2

private theorem complex_gauss_pair (x y : ℤ) :
    GaussianInt.toComplex (⟨x,y⟩ : GaussianInt) = x + y * Complex.I :=
  GaussianInt.toComplex_def' x y

private theorem tetraVolume_rep (a b c d : Vertex) (ho : allDistinct a b c d → signedOrbit a b c d) :
    tetraVolume (complexRep a) (complexRep b) (complexRep c) (complexRep d) =
      (shapeSign a b c d : ℝ) * dilog Complex.I := by
  classical
  by_cases h : allDistinct a b c d
  · have hd : crossDen a b c d ≠ 0 :=
      mul_ne_zero (fun he => h.2.2.1 ((projectiveDet_eq_zero _ _).1 he))
        (fun he => h.2.2.2.1 ((projectiveDet_eq_zero _ _).1 he))
    have hv := ho h
    simp only [tetraVolume, complexRep_allDetNe, shapeSign, h, if_true, complexRep_det]
    rw [← map_mul GaussianInt.toComplex, ← map_mul GaussianInt.toComplex]
    change dilog (GaussianInt.toComplex (crossNum a b c d) / GaussianInt.toComplex (crossDen a b c d)) = _
    by_cases hs : 0 < (crossNum a b c d * star (crossDen a b c d)).im
    · simp only [signedOrbit, if_pos hs] at hv
      rw [if_pos hs]
      rcases hv with hv | hv | hv
      · rw [complex_div_of_mul _ _ _ hd hv]
        simp [complex_gauss_pair]
      · rw [complex_div_of_mul _ _ _ hd hv]
        simpa [complex_gauss_pair] using dilog_one_pm_I.1
      · rw [complex_div_of_half _ _ _ hd hv]
        simpa [complex_gauss_pair] using dilog_half_pm_I.1
    · simp only [signedOrbit, if_neg hs] at hv
      rw [if_neg hs]
      rcases hv with hv | hv | hv
      · rw [complex_div_of_mul _ _ _ hd hv]
        simpa [complex_gauss_pair] using dilog_neg_I
      · rw [complex_div_of_mul _ _ _ hd hv]
        simpa [complex_gauss_pair, sub_eq_add_neg] using dilog_one_pm_I.2
      · rw [complex_div_of_half _ _ _ hd hv]
        simpa [complex_gauss_pair, sub_eq_add_neg] using dilog_half_pm_I.2
  · simp [tetraVolume, complexRep_allDetNe, shapeSign, h]

noncomputable def idealDetector : GaussianDetector (gaussInclusion.{u}) where
  C := matrixVolume complexPlace.{u}
  leftInvariant := matrixVolume_leftInvariant _
  cocycle := matrixVolume_cocycle _
  vanishUpper := fun a b c d => matrixVolume_upper _ _ _ _ _ a.property b.property
  value := dilog Complex.I
  value_ne_zero := dilog_I_pos.ne'
  hexagonValue f j k h a b := by
    unfold matrixVolume hexAnchor
    rw [col_identity, col_edge _ (hexagon_det _ _) h, col_edge _ (hexagon_det _ _) a,
      col_edge _ (hexagon_det _ _) b, anchor_first]
    nth_rw 1 [show complexRep 0 = scale 1 (complexRep 0) by simp [scale] ]
    rw [tetraVolume_scale _ _ _ _ _ _ _ _ one_ne_zero (complex_unit_ne _) (complex_unit_ne _) (complex_unit_ne _)]
    exact tetraVolume_rep _ _ _ _ (hexagon_signedOrbit f j k)
  cuspValue f j k h a b := by
    unfold matrixVolume cuspAnchor
    rw [col_identity, col_edge _ (cusp_det _ _) h, col_edge _ (cusp_det _ _) a,
      col_edge _ (cusp_det _ _) b, cusp_first, cusp_first, cusp_first]
    nth_rw 1 [show complexRep 0 = scale 1 (complexRep 0) by simp [scale] ]
    rw [tetraVolume_scale _ _ _ _ _ _ _ _ one_ne_zero (complex_unit_ne _) (complex_unit_ne _) (complex_unit_ne _)]
    exact tetraVolume_repeated _ _ _

end OctahedronFaces


open CategoryTheory
open scoped BigOperators

private theorem projective_perm_of_finite_stabilizers
    {k G T : Type u} [Field k] [CharZero k] [Group G] [MulAction G T]
    (hfin : ∀ t : T, Finite ↥(MulAction.stabilizer G t)) :
    Projective (Rep.ofMulAction k G T) where
  factors {X Y} f p hp := by
    classical
    let q : T → MulAction.orbitRel.Quotient G T := fun t => Quotient.mk'' t
    have hq (g : G) (t : T) : q (g • t) = q t :=
      MulAction.orbitRel.Quotient.quotient_smul_eq
    have hr (t : T) : ∃ g : G, g • (q t).out = t :=
      MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1
        (Quotient.exact ((Quotient.out_eq' (q t)).symm)))
    choose σ hσ using hr
    choose v hv using (Rep.epi_iff_surjective p).1 hp
    let a (t : T) : X := by
      letI := Fintype.ofFinite (α := MulAction.stabilizer G t)
      exact (Fintype.card (MulAction.stabilizer G t) : k)⁻¹ •
        ∑ s : MulAction.stabilizer G t, X.ρ s (v (f.hom (MonoidAlgebra.single t 1)))
    have ha (t : T) (s : MulAction.stabilizer G t) : X.ρ s (a t) = a t := by
      letI := Fintype.ofFinite (α := MulAction.stabilizer G t)
      change X.ρ s.1 (a t) = a t
      simp only [a, map_smul, map_sum, ← Module.End.mul_apply, ← map_mul]
      congr 1
      exact Equiv.sum_comp (Equiv.mulLeft s)
        (fun r : MulAction.stabilizer G t => X.ρ r (v (f.hom (MonoidAlgebra.single t 1))))
    have hpa (t : T) : p.hom (a t) = f.hom (MonoidAlgebra.single t 1) := by
      letI := Fintype.ofFinite (α := MulAction.stabilizer G t)
      have hs (s : MulAction.stabilizer G t) :
          Y.ρ s (f.hom (MonoidAlgebra.single t 1)) = f.hom (MonoidAlgebra.single t 1) := by
        rw [← Rep.hom_comm_apply]
        change _ = f.hom (MonoidAlgebra.single t 1)
        rw [Representation.ofMulAction_single, s.property]
      simp only [a, map_smul, map_sum, Rep.hom_comm_apply, hv, hs, Finset.sum_const,
        Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul]
      rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
    let b (t : T) : X := X.ρ (σ t) (a ((q t).out))
    have hb (g : G) (t : T) : b (g • t) = X.ρ g (b t) := by
      let s : MulAction.stabilizer G ((q t).out) :=
        ⟨(σ (g • t))⁻¹ * (g * σ t), by
          change _ • (q t).out = (q t).out
          have hst : (σ (g • t))⁻¹ • (g • t) = (q (g • t)).out := by
            rw [← inv_smul_smul (σ (g • t)) (q (g • t)).out, hσ]
          simpa only [mul_smul, hσ, hq] using hst⟩
      have hs : σ (g • t) * s = g * σ t := by simp [s]
      simp only [b, hq, ← Module.End.mul_apply, ← map_mul, ← hs]
      rw [map_mul, Module.End.mul_apply, ha]
    let L : (Rep.ofMulAction k G T) →ₗ[k] X :=
      (Finsupp.lsum k fun t => LinearMap.toSpanSingleton k X (b t)).comp
        (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
    have hL (t : T) (r : k) : L (MonoidAlgebra.single t r) = r • b t := by
      simp [L]
    refine ⟨Rep.ofHom ⟨L, fun g => ?_⟩, ?_⟩
    · apply MonoidAlgebra.lhom_ext'
      intro t
      apply LinearMap.ext
      intro r
      change L (Representation.ofMulAction k G T g (MonoidAlgebra.single t r)) =
        X.ρ g (L (MonoidAlgebra.single t r))
      rw [Representation.ofMulAction_single, hL, hL, map_smul, hb]
    · apply Rep.hom_ext
      apply Representation.IntertwiningMap.toLinearMap_injective
      apply MonoidAlgebra.lhom_ext'
      intro t
      apply LinearMap.ext
      intro r
      change p.hom (L (MonoidAlgebra.single t r)) = f.hom (MonoidAlgebra.single t r)
      rw [hL, map_smul]
      have hh : (MonoidAlgebra.single t r : MonoidAlgebra k T) =
          r • MonoidAlgebra.single t 1 := by simp
      rw [hh]
      dsimp only [b]
      rw [Rep.hom_comm_apply, hpa, ← Rep.hom_comm_apply]
      change _ = f.hom (r • MonoidAlgebra.single t 1)
      rw [Representation.ofMulAction_single, hσ, map_smul]

private theorem homology_zero_of_truncated_resolution {k G : Type u}
    [CommRing k] [Group G] (n : ℕ)
    (P : ProjectiveResolution (Rep.trivial k G k))
    (hz : Limits.IsZero (P.complex.X n)) :
    Subsingleton (groupHomology (Rep.trivial k G k) n) := by
  classical
  let F := (Rep.coinvariantsTensor k G).obj (Rep.trivial k G k)
  have hz' : Limits.IsZero ((P.complex.coinvariantsTensorObj (Rep.trivial k G k)).X n) :=
    F.map_isZero hz
  exact ModuleCat.isZero_iff_subsingleton.1
    ((HomologicalComplex.ExactAt.of_isZero hz').isZero_homology.of_iso
      (groupHomologyIso _ n P))

open CategoryTheory.Limits HomologicalComplex
open scoped ZeroObject

private noncomputable def resolutionOfLengthTwo
    {C : Type*} [Category C] [Abelian C] [HasZeroObject C]
    {P₀ P₁ P₂ Z : C} (d₁ : P₁ ⟶ P₀) (d₂ : P₂ ⟶ P₁) (eps : P₀ ⟶ Z)
    (hw₁ : d₁ ≫ eps = 0) (hw₂ : d₂ ≫ d₁ = 0)
    (h₀ : (ShortComplex.mk d₁ eps hw₁).Exact)
    (h₁ : (ShortComplex.mk d₂ d₁ hw₂).Exact)
    [Projective P₀] [Projective P₁] [Projective P₂] [Mono d₂] [Epi eps] :
    ProjectiveResolution Z := by
  let X : ℕ → C
    | 0 => P₀
    | 1 => P₁
    | 2 => P₂
    | _ + 3 => 0
  let d : ∀ n : ℕ, X (n + 1) ⟶ X n
    | 0 => d₁
    | 1 => d₂
    | _ + 2 => 0
  have sq (n : ℕ) : d (n + 1) ≫ d n = 0 := by
    rcases n with _ | _ | n
    · exact hw₂
    · exact zero_comp
    · exact zero_comp
  let K := ChainComplex.of X d sq
  have hw : K.d 1 0 ≫ eps = 0 := by
    change ChainComplex.of.d X d (0 + 1) 0 ≫ eps = 0
    rw [ChainComplex.of_d]
    exact hw₁
  let π := (K.toSingle₀Equiv Z).symm ⟨eps, hw⟩
  have hd (n : ℕ) : K.d (n + 1) n = d n := ChainComplex.of_d ..
  refine { complex := K, projective := ?_, π := π, quasiIso := ⟨fun n => ?_⟩ }
  · intro n
    rcases n with _ | _ | _ | n
    · exact ‹Projective P₀›
    · exact ‹Projective P₁›
    · exact ‹Projective P₂›
    · exact (Limits.isZero_zero C).projective
  · rcases n with _ | n
    · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ (by
            exact K.shape 0 0 (by decide)) rfl rfl]
      have he : π.f 0 = eps := by simp [π, ChainComplex.toSingle₀Equiv]
      constructor
      · change (ShortComplex.mk (K.d 1 0) (π.f 0) _).Exact
        have exact_of_eq (f : P₁ ⟶ P₀) (g : P₀ ⟶ Z) (w : f ≫ g = 0)
            (hf : f = d₁) (hg : g = eps) : (ShortComplex.mk f g w).Exact := by
          subst f
          subst g
          exact h₀
        exact exact_of_eq _ _ _ (hd 0) he
      · change Epi (π.f 0)
        rw [he]
        exact ‹Epi eps›
    · rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..)]
      rcases n with _ | _ | n
      · rw [exactAt_iff' _ 2 1 0 (by simp) (by simp)]
        change (ShortComplex.mk (K.d 2 1) (K.d 1 0) _).Exact
        simpa only [hd 0, hd 1] using h₁
      · rw [exactAt_iff' _ 3 2 1 (by simp) (by simp)]
        change (ShortComplex.mk (K.d 3 2) (K.d 2 1) _).Exact
        have hz : K.d 3 2 = 0 := hd 2
        apply (ShortComplex.exact_iff_mono (S := ShortComplex.mk (K.d 3 2) (K.d 2 1)
          (K.d_comp_d 3 2 1)) hz).2
        change Mono (K.d 2 1)
        rw [hd 1]
        exact ‹Mono d₂›
      · exact HomologicalComplex.ExactAt.of_isZero (Limits.isZero_zero C)

private theorem vanishes_from_permutation_resolution
    {k G T₀ T₁ T₂ : Type u} [Field k] [CharZero k] [Group G]
    [MulAction G T₀] [MulAction G T₁] [MulAction G T₂]
    (hfin₀ : ∀ t : T₀, Finite ↥(MulAction.stabilizer G t))
    (hfin₁ : ∀ t : T₁, Finite ↥(MulAction.stabilizer G t))
    (hfin₂ : ∀ t : T₂, Finite ↥(MulAction.stabilizer G t))
    (d₁ : Rep.ofMulAction k G T₁ ⟶ Rep.ofMulAction k G T₀)
    (d₂ : Rep.ofMulAction k G T₂ ⟶ Rep.ofMulAction k G T₁)
    (eps : Rep.ofMulAction k G T₀ ⟶ Rep.trivial k G k)
    (hw₁ : d₁ ≫ eps = 0) (hw₂ : d₂ ≫ d₁ = 0)
    (h₀ : (ShortComplex.mk d₁ eps hw₁).Exact)
    (h₁ : (ShortComplex.mk d₂ d₁ hw₂).Exact)
    [Mono d₂] [Epi eps] (n : ℕ) :
    Subsingleton (groupHomology (Rep.trivial k G k) (n + 3)) := by
  letI := projective_perm_of_finite_stabilizers (k := k) hfin₀
  letI := projective_perm_of_finite_stabilizers (k := k) hfin₁
  letI := projective_perm_of_finite_stabilizers (k := k) hfin₂
  let P := resolutionOfLengthTwo d₁ d₂ eps hw₁ hw₂ h₀ h₁
  exact homology_zero_of_truncated_resolution (n + 3) P (Limits.isZero_zero _)

noncomputable section
namespace GeometricLists

universe v
variable {R : Type u} [CommRing R]
variable {V : Type v}

abbrev Chains (R : Type u) (V : Type v) [Zero R] := List V →₀ R

def lin {W : Type*} (f : List V → Chains R W) : Chains R V →ₗ[R] Chains R W :=
  Finsupp.lsum R fun l => LinearMap.toSpanSingleton R _ (f l)

@[simp] theorem lin_single {W : Type*} (f : List V → Chains R W) (l : List V) (r : R) :
    lin f (Finsupp.single l r) = r • f l := by simp [lin]

def cone (a : V) : Chains R V →ₗ[R] Chains R V := lin fun l => Finsupp.single (a :: l) 1

@[simp] theorem cone_single (a : V) (l : List V) (r : R) :
    cone a (Finsupp.single l r) = (Finsupp.single (a :: l) r : Chains R V) := by
  simp [cone, Finsupp.smul_single]

def boundarySimplex : List V → Chains R V
  | [] => 0
  | a :: l => Finsupp.single l 1 - cone a (boundarySimplex l)

def boundary : Chains R V →ₗ[R] Chains R V := lin boundarySimplex

@[simp] theorem boundary_single (l : List V) (r : R) :
    boundary (Finsupp.single l r) = r • boundarySimplex l := lin_single _ _ _

theorem boundary_cone (a : V) (c : Chains R V) :
    boundary (cone a c) = c - cone a (boundary c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add,hc,hd]; abel
  | single l r => simp [boundarySimplex,smul_sub]

@[simp] theorem boundary_boundary (c : Chains R V) : boundary (boundary c) = 0 := by
  have hs (l : List V) : boundary (boundarySimplex l : Chains R V) = 0 := by
    induction l with
    | nil => simp [boundarySimplex]
    | cons a l ih => simp [boundarySimplex, boundary_cone, ih]
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp [hc,hd]
  | single l r => simp [hs]

theorem boundarySimplex_eq_sum (l : List V) :
    (boundarySimplex l : Chains R V) =
      ∑ i : Fin l.length, Finsupp.single (l.eraseIdx i) ((-1 : R) ^ i.val) := by
  induction l with
  | nil => simp [boundarySimplex]
  | cons a l ih =>
    change boundarySimplex (a :: l) = ∑ i : Fin (l.length+1), _
    rw [boundarySimplex, Fin.sum_univ_succ, ih, map_sum]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, List.eraseIdx_zero,
      cone_single]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [pow_succ, mul_neg_one, Finsupp.single_neg]
    rfl

def subdivSimplex (center : List V → V) (l : List V) : Chains R V :=
  if h : l = [] then Finsupp.single [] 1 else
    cone (center l) (∑ i : Fin l.length,
      ((-1 : R) ^ i.val) • subdivSimplex center (l.eraseIdx i))
termination_by l.length
decreasing_by
  rw [List.length_eraseIdx_of_lt i.isLt]
  have hi := i.isLt
  omega

def subdiv (center : List V → V) : Chains R V →ₗ[R] Chains R V := lin (subdivSimplex center)

theorem subdiv_single (center : List V → V) (l : List V) (r : R) :
    subdiv center (Finsupp.single l r) = r • subdivSimplex center l := lin_single _ _ _

theorem subdiv_boundarySimplex (center : List V → V) (l : List V) :
    subdiv center (boundarySimplex l : Chains R V) =
      ∑ i : Fin l.length, ((-1 : R)^i.val) • subdivSimplex center (l.eraseIdx i) := by
  rw [boundarySimplex_eq_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact subdiv_single _ _ _

theorem subdiv_cons (center : List V → V) (l : List V) (hl : l ≠ []) :
    (subdivSimplex center l : Chains R V) = cone (center l) (subdiv center (boundarySimplex l)) := by
  rw [subdivSimplex, dif_neg hl, subdiv_boundarySimplex]

theorem boundary_subdiv (center : List V → V) (c : Chains R V) :
    boundary (subdiv center c) = subdiv center (boundary c) := by
  have h (l : List V) :
      boundary (subdivSimplex center l : Chains R V) = subdiv center (boundarySimplex l) := by
    generalize hn : l.length = n
    induction n using Nat.strongRecOn generalizing l with
    | ind n ih =>
      by_cases hl : l = []
      · subst l
        rw [subdivSimplex, dif_pos rfl]
        simp [boundarySimplex]
      · rw [subdiv_cons center l hl, boundary_cone, sub_eq_self]
        suffices he : boundary (subdiv center (boundarySimplex l : Chains R V)) = 0 by
          rw [he,map_zero]
        calc
          _ = subdiv center (boundary (boundarySimplex l : Chains R V)) := by
            rw [subdiv_boundarySimplex, boundarySimplex_eq_sum, map_sum, map_sum, map_sum]
            apply Finset.sum_congr rfl
            intro i hi
            rw [map_smul, boundary_single, map_smul,
              ih (l.eraseIdx i).length (by rw [← hn, List.length_eraseIdx_of_lt i.isLt]; have hi := i.isLt; omega) _ rfl]
          _ = 0 := by
            rw [show boundarySimplex l = boundary (Finsupp.single l 1 : Chains R V) by simp,
              boundary_boundary,map_zero]
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single l r => simp [subdiv_single,h]

def relabel {W : Type*} (f : V → W) : Chains R V →ₗ[R] Chains R W :=
  lin fun l => Finsupp.single (l.map f) 1

@[simp] theorem relabel_single {W : Type*} (f : V → W) (l : List V) (r : R) :
    relabel f (Finsupp.single l r) = (Finsupp.single (l.map f) r : Chains R W) := by
  simp [relabel,Finsupp.smul_single]

theorem relabel_cone {W : Type*} (f : V → W) (a : V) (c : Chains R V) :
    relabel f (cone a c) = cone (f a) (relabel f c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single l r => simp

theorem relabel_boundary {W : Type*} (f : V → W) (c : Chains R V) :
    relabel f (boundary c) = boundary (relabel f c) := by
  have h (l : List V) :
      relabel f (boundarySimplex l : Chains R V) = boundarySimplex (l.map f) := by
    induction l with
    | nil => simp [boundarySimplex]
    | cons a l ih => simp [boundarySimplex, relabel_cone, ih]
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single l r => simp [h]

end GeometricLists


namespace GeometricLists

open Set
open scoped BigOperators

variable {R V : Type*} [CommRing R]

theorem mem_support_lin {W : Type*} (f : List V → Chains R W) {c : Chains R V}
    {m : List W} (hm : m ∈ (lin f c).support) :
    ∃ l ∈ c.support, m ∈ (f l).support := by
  classical
  by_contra! hn
  have he : c = ∑ l ∈ c.support, Finsupp.single l (c l) := (Finsupp.sum_single c).symm
  have hz : (lin f c) m = 0 := by
    conv_lhs => rw [he]
    simp only [map_sum,lin_single,Finsupp.finset_sum_apply,Finsupp.smul_apply]
    exact Finset.sum_eq_zero fun l hl => by rw [Finsupp.notMem_support_iff.mp (hn l hl),smul_zero]
  exact Finsupp.mem_support_iff.mp hm hz

theorem mem_support_cone (a : V) {c : Chains R V} {m : List V}
    (hm : m ∈ (cone a c).support) : ∃ l ∈ c.support, m = a :: l := by
  obtain ⟨l,hl,hm⟩ := mem_support_lin (fun l => Finsupp.single (a :: l) 1) hm
  exact ⟨l,hl,Finset.mem_singleton.mp (Finsupp.support_single_subset hm)⟩

theorem mem_support_subdiv_step (center : List V → V) {l m : List V} (hl : l ≠ [])
    (hm : m ∈ (subdivSimplex center l : Chains R V).support) :
    ∃ i : Fin l.length, ∃ t ∈ (subdivSimplex center (l.eraseIdx i) : Chains R V).support,
      m = center l :: t := by
  classical
  rw [subdiv_cons _ _ hl,subdiv_boundarySimplex] at hm
  obtain ⟨t,ht,rfl⟩ := mem_support_cone _ hm
  have he := Finsupp.mem_support_iff.mp ht
  rw [Finsupp.finset_sum_apply] at he
  obtain ⟨i,hi,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  refine ⟨i,t,Finsupp.mem_support_iff.mpr ?_,rfl⟩
  intro hz
  simp [Finsupp.smul_apply,hz] at h

theorem mem_support_subdivSimplex (center : List V → V) {l m : List V}
    (hm : m ∈ (subdivSimplex center l : Chains R V).support) :
    m.length = l.length := by
  generalize hn : l.length = n
  induction n using Nat.strongRecOn generalizing l m with
  | ind n ih =>
    by_cases hl : l = []
    · subst l
      rw [subdivSimplex,dif_pos rfl] at hm
      have he : m = [] := Finset.mem_singleton.mp (Finsupp.support_single_subset hm)
      simpa [he] using hn
    · obtain ⟨i,t,ht,rfl⟩ := mem_support_subdiv_step center hl hm
      have he := List.length_eraseIdx_add_one i.isLt
      have hi : (l.eraseIdx ↑i).length < n := by omega
      rw [List.length_cons, ih _ hi ht rfl,he,hn]

theorem mem_subdivSimplex_center (center : List V → V) {l m : List V}
    (hm : m ∈ (subdivSimplex center l : Chains R V).support)
    {x : V} (hx : x ∈ m) :
    ∃ k : List V, k ≠ [] ∧ k.Sublist l ∧ x = center k := by
  generalize hn : l.length = n
  induction n using Nat.strongRecOn generalizing l m with
  | ind n ih =>
    by_cases hl : l = []
    · subst l
      rw [subdivSimplex,dif_pos rfl] at hm
      have he : m = [] := Finset.mem_singleton.mp (Finsupp.support_single_subset hm)
      simp [he] at hx
    · obtain ⟨i,t,ht,rfl⟩ := mem_support_subdiv_step center hl hm
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨l,hl,List.Sublist.refl _,rfl⟩
      · have he := List.length_eraseIdx_add_one i.isLt
        have hi : (l.eraseIdx ↑i).length < n := by omega
        obtain ⟨k,hk,hkl,e⟩ := ih _ hi ht hx rfl
        exact ⟨k,hk,hkl.trans (List.eraseIdx_sublist _ _),e⟩

end GeometricLists


namespace GeometricLists

open Set
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def listHull (l : List E) : Set E := convexHull ℝ {x | x ∈ l}

def mean (l : List E) : E :=
  (l.length : ℝ)⁻¹ • ∑ i : Fin l.length, l.get i

theorem mean_mem_hull {l : List E} (h : l ≠ []) : mean l ∈ listHull l := by
  have hn : 0 < (l.length : ℝ) := by
    exact_mod_cast List.length_pos_iff.mpr h
  have he := Finset.univ.centerMass_mem_convexHull
    (R := ℝ) (w := fun _ : Fin l.length => 1) (z := l.get)
    (fun _ _ => zero_le_one) (by simpa using hn)
    (s := {x | x ∈ l}) (fun i _ => List.get_mem l i)
  simpa [Finset.centerMass,mean,listHull] using he

theorem mean_dist_le {l : List E} {D : ℝ} {N : ℕ}
    (hN : l.length ≤ N) (hN' : 0 < N)
    (hD : 0 ≤ D) (h : ∀ x ∈ l, ∀ y ∈ l, dist x y ≤ D)
    (hl : l ≠ []) {p : E} (hp : p ∈ listHull l) :
    dist (mean l) p ≤ (1 - (N : ℝ)⁻¹) * D := by
  have hn : 0 < (l.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr hl
  have hc : listHull l ⊆ Metric.closedBall (mean l) ((1 - (N : ℝ)⁻¹)*D) := by
    apply convexHull_min _ (convex_closedBall _ _)
    intro x hx
    rw [Metric.mem_closedBall, dist_comm]
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hx
    have he : mean l - x = (l.length : ℝ)⁻¹ • ∑ i : Fin l.length, (l.get i - x) := by
      rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ,smul_sub,smul_smul,inv_mul_cancel₀ hn.ne',one_smul]
      rfl
    rw [dist_eq_norm,he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le)]
    have hb : ‖∑ i : Fin l.length, (l.get i - x)‖ ≤ ((l.length : ℝ)-1)*D := by
      have hz : l.get j - x = 0 := sub_eq_zero.mpr hj
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),hz,add_zero]
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin l.length)).erase j, D :=
          Finset.sum_le_sum fun i _ => by
            rw [← dist_eq_norm]
            exact h _ (List.get_mem l i) _ hx
        _ = _ := by
          rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul,Nat.cast_sub (List.length_pos_iff.mpr hl)]
          norm_num
    refine (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hn.le)).trans ?_
    have hle : (N : ℝ)⁻¹ ≤ (l.length : ℝ)⁻¹ := inv_anti₀ hn (by exact_mod_cast hN)
    have hfac : (l.length : ℝ)⁻¹ * ((l.length : ℝ)-1) = 1 - (l.length : ℝ)⁻¹ := by
      rw [mul_sub,inv_mul_cancel₀ hn.ne',mul_one]
    rw [← mul_assoc,hfac]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left hle _) hD
  rw [dist_comm]
  exact Metric.mem_closedBall.mp (hc hp)

end GeometricLists

namespace GeometricLists

open Set
open scoped BigOperators

variable {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CommRing R]

theorem hull_sublist {l k : List E} (h : k.Sublist l) : listHull k ⊆ listHull l :=
  convexHull_mono fun _ hx => h.subset hx

theorem subdivSimplex_hull {l m : List E} (hm : m ∈ (subdivSimplex mean l : Chains R E).support) :
    listHull m ⊆ listHull l := by
  apply convexHull_min _ (convex_convexHull _ _)
  intro x hx
  obtain ⟨k,hk,hkl,rfl⟩ := mem_subdivSimplex_center mean hm hx
  exact hull_sublist hkl (mean_mem_hull hk)

theorem subdivSimplex_mesh {l m : List E} {N : ℕ} {D : ℝ}
    (hN : l.length ≤ N) (hN' : 0 < N) (hD : 0 ≤ D)
    (h : ∀ x ∈ l, ∀ y ∈ l, dist x y ≤ D)
    (hm : m ∈ (subdivSimplex mean l : Chains R E).support) :
    ∀ x ∈ m, ∀ y ∈ m, dist x y ≤ (1-(N : ℝ)⁻¹)*D := by
  generalize hn : l.length = n
  induction n using Nat.strongRecOn generalizing l m with
  | ind n ih =>
    by_cases hl : l = []
    · subst l
      have he : m = [] := List.length_eq_zero_iff.mp (mem_support_subdivSimplex mean hm)
      simp [he]
    · obtain ⟨i,t,ht,rfl⟩ := mem_support_subdiv_step mean hl hm
      have he := List.length_eraseIdx_add_one i.isLt
      have hi : (l.eraseIdx ↑i).length < n := by omega
      have hsub : (l.eraseIdx ↑i).Sublist l := List.eraseIdx_sublist _ _
      have htail (z : E) (hz : z ∈ t) : dist (mean l) z ≤ (1-(N : ℝ)⁻¹)*D := by
        apply mean_dist_le hN hN' hD h hl
        exact hull_sublist hsub (subdivSimplex_hull ht (subset_convexHull ℝ _ hz))
      intro x hx y hy
      rcases List.mem_cons.mp hx with rfl | hx
      · rcases List.mem_cons.mp hy with rfl | hy
        · rw [dist_self]
          exact mul_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hN'))) hD
        · exact htail y hy
      · rcases List.mem_cons.mp hy with rfl | hy
        · rw [dist_comm]
          exact htail x hx
        · exact ih _ hi (by omega) (fun a ha b hb => h a (hsub.subset ha) b (hsub.subset hb))
            ht rfl x hx y hy

end GeometricLists


namespace GeometricLists

variable {R V : Type*} [CommRing R] [PartialOrder V]

noncomputable def strictProj : Chains R V →ₗ[R] Chains R V := by
  classical
  exact lin fun l => if l.Pairwise (· < ·) then Finsupp.single l 1 else 0

theorem strictProj_single (l : List V) (r : R) :
    strictProj (Finsupp.single l r) = (by classical exact if l.Pairwise (· < ·) then
      (Finsupp.single l r : Chains R V) else 0) := by
  classical
  by_cases h : l.Pairwise (· < ·) <;> simp [strictProj,h,Finsupp.smul_single]

theorem strictProj_cone (a : V) (c : Chains R V) :
    strictProj (cone a c) = strictProj (cone a (strictProj c)) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single l r =>
    by_cases h : l.Pairwise (· < ·)
    · rw [strictProj_single,if_pos h]
    · have hn : ¬ (a :: l).Pairwise (· < ·) := fun hh => h (List.pairwise_cons.mp hh).2
      rw [strictProj_single,if_neg h,cone_single,strictProj_single,if_neg hn,map_zero,map_zero]

theorem strictProj_boundarySimplex (l : List V) (hw : l.Pairwise (· ≤ ·)) :
    strictProj (boundarySimplex l : Chains R V) = boundary (strictProj (Finsupp.single l 1)) := by
  classical
  induction l with
  | nil => simp [boundarySimplex, strictProj_single]
  | cons a l ih =>
    by_cases hs : (a :: l).Pairwise (· < ·)
    · rw [strictProj_single,if_pos hs,boundary_single,one_smul,boundarySimplex_eq_sum,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hi := hs.sublist (List.eraseIdx_sublist (a :: l) i.val)
      rw [strictProj_single,if_pos hi]
    · rw [strictProj_single,if_neg hs,map_zero]
      have hw' := List.pairwise_cons.mp hw
      by_cases ht : l.Pairwise (· < ·)
      · cases l with
        | nil => exact (hs (by simp)).elim
        | cons b k =>
          have hab := hw'.1 b (by simp)
          have he : a = b := by
            by_contra hn
            apply hs
            rw [List.pairwise_cons]
            refine ⟨?_,ht⟩
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact lt_of_le_of_ne hab hn
            · exact hab.trans_lt ((List.pairwise_cons.mp ht).1 _ hx)
          subst b
          have hd : (boundarySimplex (a :: a :: k) : Chains R V) =
              cone a (cone a (boundarySimplex k)) := by
            simp only [boundarySimplex,map_sub,cone_single]
            abel
          rw [hd]
          -- Both occurrences of the initial vertex persist under double coning.
          have hh (c : Chains R V) : strictProj (cone a (cone a c)) = 0 := by
            induction c using Finsupp.induction_linear with
            | zero => simp
            | add x y hx hy => simp [hx,hy]
            | single j r => simp [strictProj_single,List.pairwise_cons]
          exact hh (boundarySimplex k)
      · rw [boundarySimplex,map_sub,strictProj_single,if_neg ht,
          strictProj_cone a (boundarySimplex l),ih hw'.2,strictProj_single,if_neg ht]
        simp

end GeometricLists

namespace GeometricLists

variable {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CommRing R]

def subdivRounds (j : ℕ) (c : Chains R E) : Chains R E :=
  (subdiv mean)^[j] c

theorem boundary_subdivRounds (j : ℕ) (c : Chains R E) :
    boundary (subdivRounds j c) = subdivRounds j (boundary c) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [subdivRounds,Function.iterate_succ_apply'] at ih ⊢
    rw [boundary_subdiv,ih]

theorem subdivRounds_control (j : ℕ) (c : Chains R E) (S : Set E)
    (N : ℕ) (hN : 0 < N) (D : ℝ) (hD : 0 ≤ D)
    (hc : ∀ l ∈ c.support, l.length ≤ N ∧ listHull l ⊆ S ∧
      ∀ x ∈ l, ∀ y ∈ l, dist x y ≤ D) :
    ∀ l ∈ (subdivRounds j c).support, l.length ≤ N ∧ listHull l ⊆ S ∧
      ∀ x ∈ l, ∀ y ∈ l, dist x y ≤ (1-(N : ℝ)⁻¹)^j * D := by
  have hfactor : 0 ≤ 1-(N : ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hN))
  induction j with
  | zero => simpa [subdivRounds] using hc
  | succ j ih =>
    intro m hm
    change m ∈ ((subdiv mean)^[j+1] c).support at hm
    rw [Function.iterate_succ_apply'] at hm
    obtain ⟨l,hl,hm⟩ := mem_support_lin (subdivSimplex mean) hm
    obtain ⟨hlN,hlS,hlD⟩ := ih l hl
    refine ⟨(mem_support_subdivSimplex mean hm).trans_le hlN,
      (subdivSimplex_hull hm).trans hlS, ?_⟩
    simpa only [pow_succ',mul_assoc] using
      (subdivSimplex_mesh hlN hN (mul_nonneg (pow_nonneg hfactor _) hD) hlD hm)

end GeometricLists

namespace GeometricLists

variable {R V W M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]

theorem linear_agree (f g : Chains R V →ₗ[R] M) (c : Chains R V)
    (h : ∀ l ∈ c.support, f (Finsupp.single l 1) = g (Finsupp.single l 1)) :
    f c = g c := by
  classical
  have he : c = ∑ l ∈ c.support, Finsupp.single l (c l) := (Finsupp.sum_single c).symm
  conv_lhs => rw [he]
  conv_rhs => rw [he]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hs : Finsupp.single l (c l) = (c l) • (Finsupp.single l 1 : Chains R V) := by simp
  rw [hs,map_smul,map_smul,h l hl]

theorem mem_support_relabel (f : V → W) {c : Chains R V} {m : List W}
    (h : m ∈ (relabel f c).support) : ∃ l ∈ c.support, m = l.map f := by
  obtain ⟨l,hl,hm⟩ := mem_support_lin (fun l => Finsupp.single (l.map f) 1) h
  exact ⟨l,hl,Finset.mem_singleton.mp (Finsupp.support_single_subset hm)⟩

theorem mem_support_boundary {c : Chains R V} {m : List V}
    (hm : m ∈ (boundary c).support) :
    ∃ l ∈ c.support, ∃ i : Fin l.length, m = l.eraseIdx i := by
  classical
  obtain ⟨l,hl,hm⟩ := mem_support_lin boundarySimplex hm
  have hn := Finsupp.mem_support_iff.mp hm
  rw [boundarySimplex_eq_sum,Finsupp.finset_sum_apply] at hn
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  exact ⟨l,hl,i,by_contra fun h => hi (Finsupp.single_eq_of_ne h)⟩

theorem boundarySimplex_tail (a : V) (l : List V) (ha : a ∉ l) :
    (boundarySimplex (a :: l) : Chains R V) l = 1 := by
  rw [boundarySimplex,Finsupp.sub_apply,Finsupp.single_eq_same]
  have hz : cone a (boundarySimplex l : Chains R V) l = 0 := by
    by_contra hn
    obtain ⟨m,hm,he⟩ := mem_support_cone a (Finsupp.mem_support_iff.mpr hn)
    exact ha (he.symm ▸ List.mem_cons_self)
  rw [hz,sub_zero]

variable [PartialOrder V]

theorem mem_support_strictProj {c : Chains R V} {l : List V}
    (hl : l ∈ (strictProj c).support) : l ∈ c.support ∧ l.Pairwise (· < ·) := by
  classical
  obtain ⟨m,hm,hl⟩ := mem_support_lin
    (fun k => if k.Pairwise (· < ·) then Finsupp.single k 1 else 0) hl
  split at hl
  · have := Finset.mem_singleton.mp (Finsupp.support_single_subset hl)
    subst l
    exact ⟨hm,by assumption⟩
  · simp at hl

theorem boundary_strictProj (c : Chains R V)
    (hc : ∀ l ∈ c.support, l.Pairwise (· ≤ ·)) :
    boundary (strictProj c) = strictProj (boundary c) := by
  apply linear_agree (boundary.comp strictProj) (strictProj.comp boundary) c
  intro l hl
  simpa only [LinearMap.comp_apply,boundary_single,one_smul] using
    (strictProj_boundarySimplex (R := R) l (hc l hl)).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def roundsLinear (j : ℕ) : Chains R E →ₗ[R] Chains R E :=
  Nat.rec LinearMap.id (fun _ f => (subdiv mean).comp f) j

theorem roundsLinear_apply (j : ℕ) (c : Chains R E) :
    roundsLinear j c = subdivRounds j c := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change subdiv mean (roundsLinear j c) = _
    rw [ih]
    exact Function.iterate_succ_apply' (⇑(subdiv mean)) j c |>.symm

theorem roundsLinear_support (j : ℕ) (c : Chains R E) {m : List E}
    (hm : m ∈ (roundsLinear j c).support) :
    ∃ l ∈ c.support, m.length = l.length ∧ listHull m ⊆ listHull l := by
  induction j generalizing m with
  | zero => exact ⟨m,hm,rfl,fun _ hx => hx⟩
  | succ j ih =>
    change m ∈ (subdiv mean (roundsLinear j c)).support at hm
    obtain ⟨k,hk,hm⟩ := mem_support_lin (subdivSimplex mean) hm
    obtain ⟨l,hl,hlen,hh⟩ := ih hk
    exact ⟨l,hl,(mem_support_subdivSimplex mean hm).trans hlen,
      (subdivSimplex_hull hm).trans hh⟩

end GeometricLists

end

namespace GaussianSpine

noncomputable section


private def gaussRound (z : ℂ) : GaussianInt := ⟨round z.re, round z.im⟩

private def gaussResidue (z : ℂ) : ℂ := z - GaussianInt.toComplex (gaussRound z)

private theorem gaussRound_re (z : ℂ) :
    (GaussianInt.toComplex (gaussRound z)).re = (round z.re : ℝ) := by
  simp [gaussRound, GaussianInt.toComplex_def]

private theorem gaussRound_im (z : ℂ) :
    (GaussianInt.toComplex (gaussRound z)).im = (round z.im : ℝ) := by
  simp [gaussRound, GaussianInt.toComplex_def]

private theorem gaussResidue_re_bound (z : ℂ) : |(gaussResidue z).re| ≤ 1 / 2 := by
  simpa only [gaussResidue, Complex.sub_re, gaussRound_re] using abs_sub_round z.re

private theorem gaussResidue_im_bound (z : ℂ) : |(gaussResidue z).im| ≤ 1 / 2 := by
  simpa only [gaussResidue, Complex.sub_im, gaussRound_im] using abs_sub_round z.im

private theorem gaussResidue_min (z : ℂ) (a : GaussianInt) :
    Complex.normSq (gaussResidue z) ≤ Complex.normSq (z - GaussianInt.toComplex a) := by
  apply GaussianInt.normSq_le_normSq_of_re_le_of_im_le
  · rw [gaussResidue, Complex.sub_re, Complex.sub_re, gaussRound_re, ← GaussianInt.intCast_re]
    exact round_le z.re a.re
  · rw [gaussResidue, Complex.sub_im, Complex.sub_im, gaussRound_im, ← GaussianInt.intCast_im]
    exact round_le z.im a.im

private theorem gaussResidue_sq_le (z : ℂ) : Complex.normSq (gaussResidue z) ≤ 1 / 2 := by
  have hre := abs_le.mp (gaussResidue_re_bound z)
  have him := abs_le.mp (gaussResidue_im_bound z)
  rw [Complex.normSq_apply]
  nlinarith [mul_nonneg (sub_nonneg.mpr hre.2) (sub_nonneg.mpr hre.1),
    mul_nonneg (sub_nonneg.mpr him.2) (sub_nonneg.mpr him.1)]

private def gaussThreshold (z : ℂ) : ℝ := 1 - Complex.normSq (gaussResidue z)

private theorem gaussThreshold_bounds (z : ℂ) :
    1 / 2 ≤ gaussThreshold z ∧ gaussThreshold z ≤ 1 := by
  unfold gaussThreshold
  constructor <;> linarith [gaussResidue_sq_le z, Complex.normSq_nonneg (gaussResidue z)]

private theorem gaussInt_norm_cases (a : GaussianInt) (ha : a ≠ 0) :
    Complex.normSq (GaussianInt.toComplex a) = 1 ∨
      2 ≤ Complex.normSq (GaussianInt.toComplex a) := by
  have hpos : (0 : ℝ) < (a.norm : ℝ) := by
    rw [GaussianInt.intCast_real_norm]
    apply Complex.normSq_pos.mpr
    intro h
    apply ha
    exact GaussianInt.toComplex_injective (h.trans (map_zero _).symm)
  have hn : 0 < a.norm := by exact_mod_cast hpos
  rcases show a.norm = 1 ∨ 2 ≤ a.norm by omega with h | h
  · left
    rw [← GaussianInt.intCast_real_norm, h]
    norm_num
  · right
    rw [← GaussianInt.intCast_real_norm]
    exact_mod_cast h

private theorem gaussInt_unit_of_normSq_eq_one (a : GaussianInt)
    (h : Complex.normSq (GaussianInt.toComplex a) = 1) : IsUnit a := by
  apply (Zsqrtd.norm_eq_one_iff' (by norm_num) a).1
  rw [← GaussianInt.intCast_real_norm] at h
  exact_mod_cast h

private def gaussChart (z : ℂ) (t : ℝ) (a b : GaussianInt) : ℝ :=
  Complex.normSq (GaussianInt.toComplex a + z * GaussianInt.toComplex b) +
    t * Complex.normSq (GaussianInt.toComplex b)

private theorem gaussChart_threshold_eq (z : ℂ) (t : ℝ) :
    gaussChart z t (-gaussRound z) 1 = 1 + (t - gaussThreshold z) := by
  simp only [gaussChart, map_neg, map_one, mul_one, Complex.normSq_one]
  unfold gaussThreshold gaussResidue
  have h : -GaussianInt.toComplex (gaussRound z) + z = z - GaussianInt.toComplex (gaussRound z) := by
    abel
  rw [h]
  ring

-- Uniform control of every lattice vector transverse to the first shortest line.
private theorem gaussChart_lower (z : ℂ) (t : ℝ) (ht : gaussThreshold z ≤ t)
    (a b : GaussianInt) (hb : b ≠ 0) :
    1 + (t - gaussThreshold z) ≤ gaussChart z t a b := by
  rcases gaussInt_norm_cases b hb with hb₁ | hb₂
  · obtain ⟨u, rfl⟩ := gaussInt_unit_of_normSq_eq_one b hb₁
    let v : GaussianInt := -(a * ((u⁻¹ : GaussianIntˣ) : GaussianInt))
    have hfactor : (z - GaussianInt.toComplex v) * GaussianInt.toComplex (u : GaussianInt) =
        GaussianInt.toComplex a + z * GaussianInt.toComplex (u : GaussianInt) := by
      simp [v, add_mul, mul_assoc, ← map_mul, add_comm]
    have hmin := gaussResidue_min z v
    unfold gaussChart
    rw [← hfactor, Complex.normSq_mul, hb₁, mul_one, mul_one]
    unfold gaussThreshold
    linarith
  · have hbound := (gaussThreshold_bounds z).1
    have hnonneg : 0 ≤ t := by linarith
    have hmul := mul_le_mul_of_nonneg_left hb₂ hnonneg
    have hsq := Complex.normSq_nonneg (GaussianInt.toComplex a + z * GaussianInt.toComplex b)
    unfold gaussChart
    linarith

private theorem gaussChart_normalized_iff (z : ℂ) (t : ℝ) :
    (∀ a b : GaussianInt, a ≠ 0 ∨ b ≠ 0 → 1 ≤ gaussChart z t a b) ↔
      gaussThreshold z ≤ t := by
  constructor
  · intro h
    have htest := h (-gaussRound z) 1 (Or.inr one_ne_zero)
    rw [gaussChart_threshold_eq] at htest
    linarith
  · intro ht a b hab
    by_cases hb : b = 0
    · subst b
      have ha := hab.resolve_right (not_not_intro rfl)
      simp only [gaussChart, map_zero, mul_zero, add_zero, Complex.normSq_zero]
      rcases gaussInt_norm_cases a ha with h | h <;> linarith
    · linarith [gaussChart_lower z t ht a b hb]

private theorem gaussChart_wellRounded_iff (z : ℂ) (t : ℝ) (ht : gaussThreshold z ≤ t) :
    (∃ a b : GaussianInt, b ≠ 0 ∧ gaussChart z t a b = 1) ↔ t = gaussThreshold z := by
  constructor
  · rintro ⟨a, b, hb, h⟩
    linarith [gaussChart_lower z t ht a b hb]
  · intro h
    refine ⟨-gaussRound z, 1, one_ne_zero, ?_⟩
    rw [gaussChart_threshold_eq, h, sub_self, add_zero]

private theorem gaussResidue_norm_infDist (z : ℂ) :
    ‖gaussResidue z‖ = Metric.infDist z (Set.range GaussianInt.toComplex) := by
  apply le_antisymm
  · apply (Metric.le_infDist (Set.range_nonempty _)).2
    rintro _ ⟨a, rfl⟩
    rw [dist_eq_norm]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    simpa only [← Complex.normSq_eq_norm_sq] using gaussResidue_min z a
  · simpa only [dist_eq_norm, gaussResidue] using
      (Metric.infDist_le_dist_of_mem (x := z)
        (show GaussianInt.toComplex (gaussRound z) ∈ Set.range GaussianInt.toComplex from ⟨_, rfl⟩))

private theorem gaussThreshold_continuous : Continuous gaussThreshold := by
  have h : gaussThreshold =
      fun z => 1 - Metric.infDist z (Set.range GaussianInt.toComplex) ^ 2 := by
    funext z
    rw [gaussThreshold, Complex.normSq_eq_norm_sq, gaussResidue_norm_infDist]
  rw [h]
  exact continuous_const.sub ((Metric.continuous_infDist_pt _).fun_pow 2)

private theorem gaussThreshold_add_gauss (z : ℂ) (a : GaussianInt) :
    gaussThreshold (z + GaussianInt.toComplex a) = gaussThreshold z := by
  unfold gaussThreshold
  congr 1
  apply le_antisymm
  · calc
      _ ≤ Complex.normSq (z + GaussianInt.toComplex a - GaussianInt.toComplex (gaussRound z + a)) :=
        gaussResidue_min _ _
      _ = _ := by simp only [gaussResidue, map_add, add_sub_add_right_eq_sub]
  · calc
      _ ≤ Complex.normSq (z - GaussianInt.toComplex (gaussRound (z + GaussianInt.toComplex a) - a)) :=
        gaussResidue_min _ _
      _ = _ := by
        simp only [gaussResidue, map_sub]
        congr 1
        abel

private theorem gaussThreshold_mul_unit (z : ℂ) (u : GaussianIntˣ)
    (hu : Complex.normSq (GaussianInt.toComplex u.val) = 1) :
    gaussThreshold (z * GaussianInt.toComplex u.val) = gaussThreshold z := by
  unfold gaussThreshold
  congr 1
  have h (a : GaussianInt) :
    Complex.normSq (z * GaussianInt.toComplex u.val - GaussianInt.toComplex (a * u.val)) =
      Complex.normSq (z - GaussianInt.toComplex a) := by
    rw [map_mul, ← sub_mul, Complex.normSq_mul, hu, mul_one]
  apply le_antisymm
  · exact (gaussResidue_min _ _).trans_eq (h (gaussRound z))
  · have hi := h (gaussRound (z * GaussianInt.toComplex u.val) * (↑u⁻¹ : GaussianInt))
    simp only [mul_assoc, Units.inv_mul, mul_one] at hi
    exact (gaussResidue_min _ _).trans_eq hi.symm

private def gaussChartHomotopy (z : ℂ) (t s : ℝ) : ℝ :=
  (1 - s) * t + s * gaussThreshold z

private theorem gaussChartHomotopy_normalized (z : ℂ) (t s : ℝ)
    (ht : gaussThreshold z ≤ t) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∀ a b : GaussianInt, a ≠ 0 ∨ b ≠ 0 → 1 ≤ gaussChart z (gaussChartHomotopy z t s) a b := by
  apply (gaussChart_normalized_iff z _).2
  unfold gaussChartHomotopy
  nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr ht)]

private theorem gaussChartHomotopy_continuous :
    Continuous (fun p : ℂ × ℝ × ℝ => gaussChartHomotopy p.1 p.2.1 p.2.2) := by
  unfold gaussChartHomotopy
  exact ((continuous_const.sub continuous_snd.snd).mul continuous_snd.fst).add
    (continuous_snd.snd.mul (gaussThreshold_continuous.comp continuous_fst))

private theorem gaussChartHomotopy_endpoints (z : ℂ) (t : ℝ) :
    gaussChartHomotopy z t 0 = t ∧ gaussChartHomotopy z t 1 = gaussThreshold z := by
  constructor <;> simp [gaussChartHomotopy]

private theorem gaussChartHomotopy_fixed (z : ℂ) (s : ℝ) :
    gaussChartHomotopy z (gaussThreshold z) s = gaussThreshold z := by
  unfold gaussChartHomotopy
  ring

private theorem gaussInt_unit_normSq (u : GaussianIntˣ) :
    Complex.normSq (GaussianInt.toComplex (u : GaussianInt)) = 1 := by
  rw [← GaussianInt.intCast_real_norm,
    (Zsqrtd.norm_eq_one_iff' (by norm_num) (u : GaussianInt)).2 u.isUnit]
  norm_num

private theorem gaussShortest_extension (Q : GaussianInt → GaussianInt → ℝ)
    (hhom : ∀ q a b : GaussianInt, Q (q * a) (q * b) =
      Complex.normSq (GaussianInt.toComplex q) * Q a b)
    (hmin : ∀ a b : GaussianInt, a ≠ 0 ∨ b ≠ 0 → 1 ≤ Q a b)
    (a b : GaussianInt) (hab : a ≠ 0 ∨ b ≠ 0) (hshort : Q a b = 1) :
    ∃ c d : GaussianInt, a * d - b * c = 1 := by
  let g := EuclideanDomain.gcd a b
  obtain ⟨x, hx⟩ := EuclideanDomain.gcd_dvd_left a b
  obtain ⟨y, hy⟩ := EuclideanDomain.gcd_dvd_right a b
  change a = g * x at hx
  change b = g * y at hy
  have hg : g ≠ 0 := by
    intro hg
    exact hab.elim (fun ha => ha (by simp [hx, hg])) (fun hb => hb (by simp [hy, hg]))
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    rcases hab with ha | hb
    · exact Or.inl (fun h => ha (by simp [hx, h]))
    · exact Or.inr (fun h => hb (by simp [hy, h]))
  have hgunit : IsUnit g := by
    rcases gaussInt_norm_cases g hg with h | h
    · exact gaussInt_unit_of_normSq_eq_one _ h
    · rw [hx, hy, hhom] at hshort
      have hin := mul_le_mul_of_nonneg_left (hmin x y hxy) (Complex.normSq_nonneg (GaussianInt.toComplex g))
      rw [mul_one, hshort] at hin
      linarith
  obtain ⟨u, hu⟩ := hgunit
  let p := EuclideanDomain.gcdA a b
  let q := EuclideanDomain.gcdB a b
  have hbez : (u : GaussianInt) = a * p + b * q := by
    rw [hu]
    exact EuclideanDomain.gcd_eq_gcd_ab a b
  refine ⟨-(q * ↑u⁻¹), p * ↑u⁻¹, ?_⟩
  calc
    _ = (a * p + b * q) * (↑u⁻¹ : GaussianInt) := by ring
    _ = 1 := by rw [← hbez, Units.mul_inv]

private def gaussChartChange (z : ℂ) (u w : GaussianIntˣ) (v : GaussianInt) : ℂ :=
  GaussianInt.toComplex (↑u⁻¹ : GaussianInt) *
    (GaussianInt.toComplex v + z * GaussianInt.toComplex (w : GaussianInt))

private theorem gaussChartChange_threshold (z : ℂ) (u w : GaussianIntˣ) (v : GaussianInt) :
    gaussThreshold (gaussChartChange z u w v) = gaussThreshold z := by
  have h : gaussChartChange z u w v =
      (z * GaussianInt.toComplex ((w * u⁻¹ : GaussianIntˣ) : GaussianInt)) +
        GaussianInt.toComplex ((↑u⁻¹ : GaussianInt) * v) := by
    simp only [gaussChartChange, Units.val_mul, map_mul]
    ring
  rw [h, gaussThreshold_add_gauss, gaussThreshold_mul_unit _ _ (gaussInt_unit_normSq _)]

private theorem gaussChartChange_value (z : ℂ) (t : ℝ) (u w : GaussianIntˣ)
    (v a b : GaussianInt) :
    gaussChart z t ((u : GaussianInt) * a + v * b) ((w : GaussianInt) * b) =
      gaussChart (gaussChartChange z u w v) t a b := by
  have hunit : GaussianInt.toComplex (u : GaussianInt) *
        GaussianInt.toComplex (↑u⁻¹ : GaussianInt) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hfactor :
      GaussianInt.toComplex ((u : GaussianInt) * a + v * b) +
        z * GaussianInt.toComplex ((w : GaussianInt) * b) =
      GaussianInt.toComplex (u : GaussianInt) *
        (GaussianInt.toComplex a + gaussChartChange z u w v * GaussianInt.toComplex b) := by
    simp only [gaussChartChange, map_add, map_mul]
    rw [mul_add (GaussianInt.toComplex (u : GaussianInt))]
    rw [show GaussianInt.toComplex (u : GaussianInt) *
      ((GaussianInt.toComplex (↑u⁻¹ : GaussianInt) *
        (GaussianInt.toComplex v + z * GaussianInt.toComplex (w : GaussianInt))) *
          GaussianInt.toComplex b) =
      (GaussianInt.toComplex v + z * GaussianInt.toComplex (w : GaussianInt)) *
        GaussianInt.toComplex b by rw [← mul_assoc, ← mul_assoc, hunit, one_mul]]
    ring
  rw [gaussChart, hfactor, Complex.normSq_mul, gaussInt_unit_normSq, one_mul]
  simp only [gaussChart, map_mul, Complex.normSq_mul, gaussInt_unit_normSq, one_mul]

private theorem gaussChartHomotopy_change (z : ℂ) (t s : ℝ) (u w : GaussianIntˣ)
    (v a b : GaussianInt) :
    gaussChart z (gaussChartHomotopy z t s)
      ((u : GaussianInt) * a + v * b) ((w : GaussianInt) * b) =
    gaussChart (gaussChartChange z u w v)
      (gaussChartHomotopy (gaussChartChange z u w v) t s) a b := by
  rw [gaussChartChange_value]
  unfold gaussChartHomotopy
  rw [gaussChartChange_threshold]

open scoped Matrix

private abbrev GaussBasis := Matrix.GeneralLinearGroup (Fin 2) GaussianInt

private theorem gaussChart_parameters {z z' : ℂ} {t t' : ℝ}
    (h : ∀ a b, gaussChart z t a b = gaussChart z' t' a b) :
    z = z' ∧ t = t' := by
  have h₀ := h 0 1
  have h₁ := h 1 1
  have hᵢ := h (⟨0,1⟩ : GaussianInt) 1
  simp only [gaussChart, map_zero, map_one, mul_one, Complex.normSq_one, zero_add] at h₀ h₁ hᵢ
  have hi : GaussianInt.toComplex (⟨0,1⟩ : GaussianInt) = Complex.I := by
    norm_num [GaussianInt.toComplex_def']
  rw [hi] at hᵢ
  have hz : z = z' := by
    apply Complex.ext
    · simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
        Complex.one_im, zero_add] at h₀ h₁
      linarith
    · simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.I_re,
        Complex.I_im, zero_add] at h₀ hᵢ
      linarith
  subst z'
  exact ⟨rfl, add_left_cancel h₀⟩

private theorem gaussBasis_inv_lower_ne_zero (g : GaussBasis) (hg : g.val 1 0 ≠ 0) :
    g⁻¹.val 1 0 ≠ 0 := by
  intro hi
  have hdet := Matrix.GeneralLinearGroup.det_ne_zero g⁻¹
  rw [Matrix.det_fin_two, hi, mul_zero, sub_zero] at hdet
  have hmul := congrArg (fun M : Matrix (Fin 2) (Fin 2) GaussianInt => M 1 0) g.mul_inv
  have h01 : (1 : Matrix (Fin 2) (Fin 2) GaussianInt) 1 0 = 0 :=
    Matrix.one_apply_ne (by decide)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hi, mul_zero, add_zero, h01] at hmul
  exact (mul_ne_zero hg fun h => hdet (by simp [h])) hmul

private theorem gaussChart_overlap_threshold (g : GaussBasis) {z z' : ℂ} {t t' : ℝ}
    (ht : gaussThreshold z ≤ t) (ht' : gaussThreshold z' ≤ t')
    (hg : g.val 1 0 ≠ 0)
    (h : ∀ a b, gaussChart z t (g.val 0 0*a + g.val 0 1*b) (g.val 1 0*a + g.val 1 1*b) =
      gaussChart z' t' a b) :
    t = gaussThreshold z ∧ t' = gaussThreshold z' := by
  constructor
  · apply (gaussChart_wellRounded_iff z t ht).1
    refine ⟨g.val 0 0, g.val 1 0, hg, ?_⟩
    simpa [gaussChart] using h 1 0
  · apply (gaussChart_wellRounded_iff z' t' ht').1
    refine ⟨g⁻¹.val 0 0, g⁻¹.val 1 0, gaussBasis_inv_lower_ne_zero g hg, ?_⟩
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) GaussianInt => M 0 0) g.mul_inv
    have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) GaussianInt => M 1 0) g.mul_inv
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h1
    rw [← h, h0, h1]
    simp [gaussChart]

private theorem gaussChartHomotopy_basis_independent (g : GaussBasis)
    {z z' : ℂ} {t t' : ℝ} (ht : gaussThreshold z ≤ t) (ht' : gaussThreshold z' ≤ t')
    (h : ∀ a b, gaussChart z t (g.val 0 0*a + g.val 0 1*b) (g.val 1 0*a + g.val 1 1*b) =
      gaussChart z' t' a b) (s : ℝ) (a b : GaussianInt) :
    gaussChart z (gaussChartHomotopy z t s) (g.val 0 0*a + g.val 0 1*b) (g.val 1 0*a + g.val 1 1*b) =
      gaussChart z' (gaussChartHomotopy z' t' s) a b := by
  by_cases hg : g.val 1 0 = 0
  · have hunit : IsUnit g.val.det := ⟨g.det, rfl⟩
    rw [Matrix.det_fin_two, hg, mul_zero, sub_zero] at hunit
    obtain ⟨u, hu⟩ := isUnit_of_mul_isUnit_left hunit
    obtain ⟨w, hw⟩ := isUnit_of_mul_isUnit_right hunit
    have htri (c d : GaussianInt) := h c d
    simp only [hg, zero_mul, zero_add, ← hu, ← hw, gaussChartChange_value] at htri
    obtain ⟨rfl, rfl⟩ := gaussChart_parameters htri
    simpa only [hg, zero_mul, zero_add, ← hu, ← hw] using
      gaussChartHomotopy_change z t s u w (g.val 0 1) a b
  · obtain ⟨rfl,rfl⟩ := gaussChart_overlap_threshold g ht ht' hg h
    simpa only [gaussChartHomotopy_fixed] using h a b

private theorem gauss_gram_identity (A B C D x y : ℂ) (t : ℝ) :
    let r := Complex.normSq A + t * Complex.normSq C
    let z := star A * B + (t : ℂ) * star C * D
    r * (Complex.normSq (A*x + B*y) + t * Complex.normSq (C*x + D*y)) =
      Complex.normSq ((r : ℂ)*x + z*y) + t * Complex.normSq (A*D - B*C) * Complex.normSq y := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, add_zero,
    sub_zero, zero_add]
  ring

private def gaussChartBasisZ (g : GaussBasis) (z : ℂ) (t : ℝ) : ℂ :=
  let A := GaussianInt.toComplex (g.val 0 0) + z * GaussianInt.toComplex (g.val 1 0)
  let B := GaussianInt.toComplex (g.val 0 1) + z * GaussianInt.toComplex (g.val 1 1)
  let C := GaussianInt.toComplex (g.val 1 0)
  let D := GaussianInt.toComplex (g.val 1 1)
  (star A * B + (t : ℂ) * star C * D) /
    (gaussChart z t (g.val 0 0) (g.val 1 0) : ℂ)

private theorem gaussChart_change_explicit (g : GaussBasis) (z : ℂ) (t : ℝ)
    (hr : gaussChart z t (g.val 0 0) (g.val 1 0) ≠ 0) (a b : GaussianInt) :
      gaussChart z t (g.val 0 0*a + g.val 0 1*b) (g.val 1 0*a + g.val 1 1*b) /
        gaussChart z t (g.val 0 0) (g.val 1 0) =
      gaussChart (gaussChartBasisZ g z t)
        (t / gaussChart z t (g.val 0 0) (g.val 1 0)^2) a b := by
  let p := GaussianInt.toComplex
  let A := p (g.val 0 0) + z * p (g.val 1 0)
  let B := p (g.val 0 1) + z * p (g.val 1 1)
  let C := p (g.val 1 0)
  let D := p (g.val 1 1)
  let r := Complex.normSq A + t * Complex.normSq C
  let W := star A * B + (t : ℂ) * star C * D
  have hr' : r ≠ 0 := hr
  have hdet : A*D - B*C = p (g.det : GaussianInt) := by
    change A*D - B*C = p g.val.det
    simp only [Matrix.det_fin_two, map_sub, map_mul, A, B, C, D]
    ring
  have hn : Complex.normSq (A*D-B*C) = 1 := by
    rw [hdet]
    exact gaussInt_unit_normSq g.det
  have h := gauss_gram_identity A B C D (p a) (p b) t
  dsimp only at h
  change r * (Complex.normSq (A*p a+B*p b) + t * Complex.normSq (C*p a+D*p b)) =
    Complex.normSq ((r : ℂ)*p a+W*p b) + t*Complex.normSq (A*D-B*C)*Complex.normSq (p b) at h
  have hre : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr'
  have hz : (r : ℂ)*p a+W*p b = (r : ℂ)*(p a+(W/(r : ℂ))*p b) := by
    field_simp
    <;> ring
  rw [hn, mul_one, hz, Complex.normSq_mul, Complex.normSq_ofReal] at h
  have he₁ : p (g.val 0 0*a + g.val 0 1*b) + z*p (g.val 1 0*a + g.val 1 1*b) =
      A*p a+B*p b := by
    simp only [A,B,map_add,map_mul]
    ring
  have he₂ : p (g.val 1 0*a + g.val 1 1*b) = C*p a+D*p b := by
    simp only [C,D,map_add,map_mul]
  change (Complex.normSq (p (g.val 0 0*a + g.val 0 1*b) + z*p (g.val 1 0*a + g.val 1 1*b)) +
      t * Complex.normSq (p (g.val 1 0*a + g.val 1 1*b)))/r =
    Complex.normSq (p a+(W/(r : ℂ))*p b) + (t/r^2)*Complex.normSq (p b)
  rw [he₁, he₂]
  calc
    _ = (r * (Complex.normSq (A*p a+B*p b) + t * Complex.normSq (C*p a+D*p b))) / r^2 := by
      field_simp [hr']
      <;> ring
    _ = _ := by
      rw [h]
      field_simp [hr']
      <;> ring

private theorem gaussChart_change_normalized (g : GaussBasis) (z : ℂ) (t : ℝ)
    (hr : gaussChart z t (g.val 0 0) (g.val 1 0) ≠ 0) :
    ∃ z' : ℂ, ∀ a b : GaussianInt,
      gaussChart z t (g.val 0 0*a + g.val 0 1*b) (g.val 1 0*a + g.val 1 1*b) /
        gaussChart z t (g.val 0 0) (g.val 1 0) =
      gaussChart z' (t / gaussChart z t (g.val 0 0) (g.val 1 0)^2) a b := by
  exact ⟨gaussChartBasisZ g z t, gaussChart_change_explicit g z t hr⟩

private theorem gaussChart_to_square (z : ℂ) :
    ∃ m : GaussianInt, ∃ w : ℂ, |w.re| ≤ 1/2 ∧ |w.im| ≤ 1/2 ∧
      ∀ a b : GaussianInt, gaussChart z (gaussThreshold z) (a-m*b) b =
        Complex.normSq (GaussianInt.toComplex a+w*GaussianInt.toComplex b) +
          (1-Complex.normSq w)*Complex.normSq (GaussianInt.toComplex b) := by
  refine ⟨gaussRound z, gaussResidue z, gaussResidue_re_bound z, gaussResidue_im_bound z, ?_⟩
  intro a b
  unfold gaussChart gaussThreshold
  rw [map_sub, map_mul]
  congr 2
  unfold gaussResidue
  ring

private theorem normSq_sub_le (x y : ℂ) :
    Complex.normSq (x-y) ≤ 2 * Complex.normSq x + 2 * Complex.normSq y := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  nlinarith [sq_nonneg (x.re+y.re), sq_nonneg (x.im+y.im)]

private theorem gaussChart_bounded (z : ℂ) (t ε M B : ℝ) (hε : 0 < ε)
    (ht : ε ≤ t) (hz : Complex.normSq z ≤ M) (a b : GaussianInt)
    (h : gaussChart z t a b ≤ B) :
    Complex.normSq (GaussianInt.toComplex b) ≤ B/ε ∧
      Complex.normSq (GaussianInt.toComplex a) ≤ 2*B + 2*M*(B/ε) := by
  let p := GaussianInt.toComplex
  have h₀ : 0 ≤ M := (Complex.normSq_nonneg _).trans hz
  have h₁ : Complex.normSq (p a+z*p b) ≤ B :=
    le_trans (le_add_of_nonneg_right (mul_nonneg (hε.le.trans ht) (Complex.normSq_nonneg _))) h
  have h₂ : Complex.normSq (p b) ≤ B/ε := by
    apply (le_div_iff₀ hε).2
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right ht (Complex.normSq_nonneg _)).trans
      ((le_add_of_nonneg_left (Complex.normSq_nonneg _)).trans h)
  refine ⟨h₂, ?_⟩
  have hb := normSq_sub_le (p a+z*p b) (z*p b)
  rw [add_sub_cancel_right, Complex.normSq_mul] at hb
  exact hb.trans (by linarith [mul_le_mul hz h₂ (Complex.normSq_nonneg _) h₀])

private theorem gaussianInt_finite_complex_ball (B : ℝ) :
    Finite {a : GaussianInt | Complex.normSq (GaussianInt.toComplex a) ≤ B} := by
  let k : ℤ := ⌈max 1 B⌉
  let S : Set ℤ := Set.Icc (-k) k
  have hk : B ≤ (k : ℝ) := (le_max_right _ _).trans (Int.le_ceil _)
  have h₁ : 1 ≤ (k : ℝ) := (le_max_left _ _).trans (Int.le_ceil _)
  have bound (x y : ℤ) (h : (x : ℝ)^2 + (y : ℝ)^2 ≤ B) : x ∈ S := by
    have hx : (x : ℝ)^2 ≤ (k : ℝ) := by nlinarith [sq_nonneg (y : ℝ)]
    have hkk : (k : ℝ) ≤ (k : ℝ)^2 := by nlinarith
    have hxm := hx.trans hkk
    constructor
    · exact_mod_cast (show -(k : ℝ) ≤ (x : ℝ) by nlinarith)
    · exact_mod_cast (show (x : ℝ) ≤ (k : ℝ) by nlinarith)
  refine Finite.of_injective (β := S × S) (fun a => ?_) ?_
  · have h := a.2
    change Complex.normSq (a.1 : ℂ) ≤ B at h
    rw [Complex.normSq_apply, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im] at h
    exact (⟨a.1.re, bound a.1.re a.1.im (by nlinarith)⟩, ⟨a.1.im, bound a.1.im a.1.re (by nlinarith)⟩)
  · intro a b h
    apply Subtype.ext
    exact Zsqrtd.ext (congrArg (fun p : S × S => (p.1 : ℤ)) h)
      (congrArg (fun p : S × S => (p.2 : ℤ)) h)

private theorem gaussChart_finite_sublevel (z : ℂ) (t : ℝ) (ht : 0 < t) (B : ℝ) :
    Finite {p : GaussianInt × GaussianInt | gaussChart z t p.1 p.2 ≤ B} := by
  let M := Complex.normSq z
  let P := {a : GaussianInt | Complex.normSq (GaussianInt.toComplex a) ≤ 2*B+2*M*(B/t)}
  let Q := {b : GaussianInt | Complex.normSq (GaussianInt.toComplex b) ≤ B/t}
  letI : Finite P := gaussianInt_finite_complex_ball _
  letI : Finite Q := gaussianInt_finite_complex_ball _
  refine Finite.of_injective (β := P × Q) (fun v => ?_) ?_
  · have hv := gaussChart_bounded z t t M B ht le_rfl le_rfl _ _ v.2
    exact (⟨v.1.1, hv.2⟩, ⟨v.1.2, hv.1⟩)
  · intro a b h
    exact Subtype.ext (Prod.ext (congrArg (fun p : P × Q => p.1.val) h)
      (congrArg (fun p : P × Q => p.2.val) h))

set_option maxHeartbeats 2000000 in
private theorem gaussChart_shortest (z : ℂ) (t : ℝ) (ht : 0 < t) :
    ∃ a b : GaussianInt, (a ≠ 0 ∨ b ≠ 0) ∧
      ∀ x y : GaussianInt, x ≠ 0 ∨ y ≠ 0 → gaussChart z t a b ≤ gaussChart z t x y := by
  classical
  let S := {p : GaussianInt × GaussianInt | (p.1 ≠ 0 ∨ p.2 ≠ 0) ∧ gaussChart z t p.1 p.2 ≤ 1}
  letI := gaussChart_finite_sublevel z t ht 1
  have hlarge : ({p : GaussianInt × GaussianInt | gaussChart z t p.1 p.2 ≤ 1} : Set _).Finite :=
    Set.toFinite _
  have hf : S.Finite := hlarge.subset (fun _ hv => hv.2)
  have he : (1,0) ∈ S := ⟨Or.inl one_ne_zero, by simp [gaussChart]⟩
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image hf.toFinset
    (fun p => gaussChart z t p.1 p.2) ⟨_, hf.mem_toFinset.mpr he⟩
  have hv' := hf.mem_toFinset.mp hv
  refine ⟨v.1, v.2, hv'.1, fun x y hxy => ?_⟩
  by_cases h : gaussChart z t x y ≤ 1
  · exact hmin (x,y) (hf.mem_toFinset.mpr ⟨hxy,h⟩)
  · exact hv'.2.trans (le_of_not_ge h)

private theorem gaussChart_pos (z : ℂ) {t : ℝ} (ht : 0 < t)
    (a b : GaussianInt) (h : a ≠ 0 ∨ b ≠ 0) : 0 < gaussChart z t a b := by
  by_cases hb : b = 0
  · subst b
    simp only [gaussChart, map_zero, mul_zero, add_zero, Complex.normSq_zero]
    apply Complex.normSq_pos.mpr
    intro ha
    exact h.elim (fun hx => hx (GaussianInt.toComplex_injective (ha.trans (map_zero _).symm)))
      (fun hx => hx rfl)
  · have hp : Complex.normSq (GaussianInt.toComplex b) > 0 := by
      apply Complex.normSq_pos.mpr
      intro h
      exact hb (GaussianInt.toComplex_injective (h.trans (map_zero _).symm))
    exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (mul_pos ht hp)

private theorem gaussChart_mul (z : ℂ) (t : ℝ) (q a b : GaussianInt) :
    gaussChart z t (q*a) (q*b) =
      Complex.normSq (GaussianInt.toComplex q) * gaussChart z t a b := by
  simp only [gaussChart, map_mul]
  rw [show GaussianInt.toComplex q * GaussianInt.toComplex a + z *
      (GaussianInt.toComplex q * GaussianInt.toComplex b) =
      GaussianInt.toComplex q * (GaussianInt.toComplex a+z*GaussianInt.toComplex b) by ring]
  simp only [Complex.normSq_mul]
  ring

private theorem gaussChart_normalized_basis (z : ℂ) (t : ℝ) (ht : 0 < t) :
    ∃ (g : GaussBasis) (r : ℝ) (z' : ℂ) (t' : ℝ), 0 < r ∧ gaussThreshold z' ≤ t' ∧
      ∀ a b : GaussianInt, gaussChart z t (g.val 0 0*a + g.val 0 1*b) (g.val 1 0*a + g.val 1 1*b)
        = r * gaussChart z' t' a b := by
  obtain ⟨a,b,hab,ha⟩ := gaussChart_shortest z t ht
  let r := gaussChart z t a b
  have hr : 0 < r := gaussChart_pos z ht a b hab
  have hmin (x y : GaussianInt) (hxy : x ≠ 0 ∨ y ≠ 0) : 1 ≤ gaussChart z t x y/r := by
    apply (le_div_iff₀ hr).2
    simpa only [one_mul] using ha x y hxy
  have hr₁ : gaussChart z t a b / r = 1 := div_self hr.ne'
  obtain ⟨c,d,hcd⟩ := gaussShortest_extension (fun x y => gaussChart z t x y / r)
    (by intro q x y; rw [gaussChart_mul, mul_div_assoc]) hmin a b hab hr₁
  let gSL : Matrix.SpecialLinearGroup (Fin 2) GaussianInt :=
    ⟨!![a,c;b,d], by
      rw [Matrix.det_fin_two]
      change a*d - c*b = 1
      simpa only [mul_comm c b] using hcd⟩
  let g : GaussBasis := Matrix.SpecialLinearGroup.toGL gSL
  have hga : g.val 0 0 = a := rfl
  have hgb : g.val 1 0 = b := rfl
  obtain ⟨w,hw⟩ := gaussChart_change_normalized g z t (by rw [hga,hgb]; exact hr.ne')
  simp only [hga,hgb] at hw
  change ∀ x y, _ / r = gaussChart w (t / r^2) x y at hw
  have hg_ne (x y : GaussianInt) (hxy : x ≠ 0 ∨ y ≠ 0) :
      g.val 0 0*x + g.val 0 1*y ≠ 0 ∨ g.val 1 0*x + g.val 1 1*y ≠ 0 := by
    let v : Fin 2 → GaussianInt := ![x,y]
    by_contra! hc
    have hmul : g.val *ᵥ v = 0 := by
      funext i
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
      rcases hi with rfl | rfl
      · simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, v] using hc.1
      · simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, v] using hc.2
    have hzero : v = 0 := by
      have hv := congrArg (g⁻¹.val *ᵥ ·) hmul
      rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, g.inv_mul, Matrix.one_mulVec] at hv
      exact hv
    exact hxy.elim (fun hx => hx (congrFun hzero 0)) (fun hy => hy (congrFun hzero 1))
  refine ⟨g,r,w,t/r^2,hr,?_,fun x y => ?_⟩
  · apply (gaussChart_normalized_iff _ _).1
    intro x y hxy
    rw [← hw x y, ← hga, ← hgb]
    exact hmin _ _ (hg_ne _ _ hxy)
  · rw [hga,hgb, mul_comm r]
    exact (div_eq_iff hr.ne').1 (hw x y)

open Filter
open scoped Topology

private abbrev GaussPair := GaussianInt × GaussianInt

private def chartValue (p : ℂ × ℝ) (v : GaussPair) : ℝ := gaussChart p.1 p.2 v.1 v.2

private theorem chartValue_continuous (v : GaussPair) : Continuous (fun p => chartValue p v) := by
  unfold chartValue gaussChart
  fun_prop

private theorem chartValue_locally_finite (p : ℂ × ℝ) (hp : 0 < p.2) :
    ∃ S : Finset GaussPair, ∀ᶠ q in 𝓝 p, ∀ v, chartValue q v ≤ 1 → v ∈ S := by
  let ε := p.2/2
  let M := Complex.normSq p.1+1
  let A := {a : GaussianInt | Complex.normSq (GaussianInt.toComplex a) ≤ 2*1+2*M*(1/ε)}
  let B := {b : GaussianInt | Complex.normSq (GaussianInt.toComplex b) ≤ 1/ε}
  letI : Finite A := gaussianInt_finite_complex_ball _
  letI : Finite B := gaussianInt_finite_complex_ball _
  let T : Set GaussPair := {v | v.1 ∈ A ∧ v.2 ∈ B}
  letI : Finite T := Finite.of_injective (β := A × B)
    (fun v => (⟨v.1.1,v.2.1⟩,⟨v.1.2,v.2.2⟩))
    (fun v w h => Subtype.ext (Prod.ext (congrArg (fun u : A × B => u.1.val) h)
      (congrArg (fun u : A × B => u.2.val) h)))
  have hf : T.Finite := Set.toFinite _
  refine ⟨hf.toFinset, ?_⟩
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hlt : ε < p.2 := by dsimp [ε]; linarith
  have hcont : Continuous (fun q : ℂ × ℝ => Complex.normSq q.1) :=
    Complex.continuous_normSq.comp continuous_fst
  filter_upwards [continuous_snd.continuousAt (x := p) |>.eventually_const_le hlt,
    hcont.continuousAt (x := p) |>.eventually_le_const (show Complex.normSq p.1 < M by dsimp [M]; linarith)]
    with q hq₁ hq₂ v hv
  have hb := gaussChart_bounded q.1 q.2 ε M 1 hε hq₁ hq₂ v.1 v.2 hv
  exact hf.mem_toFinset.mpr ⟨hb.2,hb.1⟩

private def chartMinimum (p : ℂ × ℝ) : ℝ :=
  sInf (chartValue p '' {v : GaussPair | v.1 ≠ 0 ∨ v.2 ≠ 0})

private theorem chartMinimum_eq (p : ℂ × ℝ) (v : GaussPair)
    (hv : v.1 ≠ 0 ∨ v.2 ≠ 0)
    (hmin : ∀ w : GaussPair, w.1 ≠ 0 ∨ w.2 ≠ 0 → chartValue p v ≤ chartValue p w) :
    chartMinimum p = chartValue p v := by
  apply IsLeast.csInf_eq
  refine ⟨⟨v,hv,rfl⟩, ?_⟩
  rintro _ ⟨w,hw,rfl⟩
  exact hmin w hw

private theorem chartMinimum_continuousAt (p : ℂ × ℝ) (hp : 0 < p.2) :
    ContinuousAt chartMinimum p := by
  classical
  obtain ⟨S, hS⟩ := chartValue_locally_finite p hp
  let T := insert ((1,0) : GaussPair) (S.filter fun v => v.1 ≠ 0 ∨ v.2 ≠ 0)
  have hT : T.Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
  have hTne (v : GaussPair) (hv : v ∈ T) : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    rcases Finset.mem_insert.mp hv with h | h
    · simpa [h] using (Or.inl one_ne_zero : (1 : GaussianInt) ≠ 0 ∨ (0 : GaussianInt) ≠ 0)
    · exact (Finset.mem_filter.mp h).2
  have hcont : ContinuousAt (fun q => T.inf' hT (chartValue q)) p :=
    ContinuousAt.finset_inf'_apply hT (fun v _ => (chartValue_continuous v).continuousAt)
  apply hcont.congr
  filter_upwards [hS, continuous_snd.continuousAt (x := p) |>.eventually_const_lt hp]
    with q hq ht
  obtain ⟨a,b,hab,hmin⟩ := gaussChart_shortest q.1 q.2 ht
  have hv₁ : chartValue q (a,b) ≤ 1 := by
    simpa [chartValue, gaussChart] using hmin 1 0 (Or.inl one_ne_zero)
  have hv₂ : ((a,b) : GaussPair) ∈ T :=
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hq _ hv₁,hab⟩)
  rw [chartMinimum_eq q (a,b) hab (fun w hw => hmin _ _ hw)]
  apply le_antisymm
  · exact Finset.inf'_le _ hv₂
  · exact Finset.le_inf' _ _ (fun v hv => hmin _ _ (hTne _ hv))

private def gaussBasisColumns (g : GaussBasis) : GaussPair × GaussPair :=
  ((g.val 0 0,g.val 1 0),(g.val 0 1,g.val 1 1))

private theorem gaussBasisColumns_injective : Function.Injective gaussBasisColumns := by
  intro g h e
  apply Units.ext
  apply Matrix.ext
  intro i j
  have hcases (k : Fin 2) : k = 0 ∨ k = 1 := by fin_cases k <;> decide
  rcases hcases i with rfl | rfl <;> rcases hcases j with rfl | rfl
  · exact congrArg (fun c : GaussPair × GaussPair => c.1.1) e
  · exact congrArg (fun c : GaussPair × GaussPair => c.2.1) e
  · exact congrArg (fun c : GaussPair × GaussPair => c.1.2) e
  · exact congrArg (fun c : GaussPair × GaussPair => c.2.2) e

private theorem gaussMinimalBases_locally_finite (p : ℂ × ℝ) (hp : 0 < p.2) :
    ∃ S : Set GaussBasis, S.Finite ∧
      ∀ᶠ q in 𝓝 p, ∀ g : GaussBasis,
        chartValue q (gaussBasisColumns g).1 ≤ 1 →
        chartValue q (gaussBasisColumns g).2 ≤ 1 → g ∈ S := by
  obtain ⟨T,hT⟩ := chartValue_locally_finite p hp
  let S := gaussBasisColumns ⁻¹' (↑(T.product T) : Set (GaussPair × GaussPair))
  refine ⟨S, Set.Finite.preimage gaussBasisColumns_injective.injOn (T.product T).finite_toSet, ?_⟩
  filter_upwards [hT] with q hq g h₁ h₂
  exact Finset.mem_product.mpr ⟨hq _ h₁,hq _ h₂⟩



open Set

private def basisAct (g : GaussBasis) (v : GaussPair) : GaussPair :=
  (g.val 0 0*v.1 + g.val 0 1*v.2, g.val 1 0*v.1 + g.val 1 1*v.2)

private theorem basisAct_one (v : GaussPair) : basisAct 1 v = v := by
  simp [basisAct, Matrix.one_apply]

private theorem basisAct_mul (g h : GaussBasis) (v : GaussPair) :
    basisAct (g*h) v = basisAct g (basisAct h v) := by
  ext <;> simp only [basisAct, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem basisAct_zero (g : GaussBasis) : basisAct g (0, 0) = (0, 0) := by
  simp [basisAct]

private theorem basisAct_inv (g : GaussBasis) (v : GaussPair) :
    basisAct g⁻¹ (basisAct g v) = v := by rw [← basisAct_mul, inv_mul_cancel, basisAct_one]

private theorem basisAct_ne (g : GaussBasis) {v : GaussPair} (hv : v ≠ (0, 0)) :
    basisAct g v ≠ (0, 0) := by
  intro h
  apply hv
  rw [← basisAct_inv g v, h, basisAct_zero]

private theorem gaussPair_ne (v : GaussPair) : v ≠ (0, 0) ↔ v.1 ≠ 0 ∨ v.2 ≠ 0 := by
  rw [Ne, Prod.ext_iff, not_and_or]

private abbrev PositiveChart := {p : ℂ × ℝ // 0 < p.2}

private theorem chartMinimum_lower (p : PositiveChart) {v : GaussPair} (hv : v ≠ (0, 0)) :
    chartMinimum p.val ≤ chartValue p.val v := by
  obtain ⟨a,b,hab,hm⟩ := gaussChart_shortest p.val.1 p.val.2 p.property
  rw [chartMinimum_eq _ (a,b) hab (fun w hw => hm _ _ hw)]
  exact hm _ _ ((gaussPair_ne v).mp hv)

private theorem chartMinimum_le_one (p : PositiveChart) : chartMinimum p.val ≤ 1 := by
  simpa [chartValue, gaussChart] using chartMinimum_lower p
    (v := (1,0)) ((gaussPair_ne (1,0)).mpr (Or.inl one_ne_zero))

private theorem chartMinimum_pos (p : PositiveChart) : 0 < chartMinimum p.val := by
  obtain ⟨a,b,hab,hm⟩ := gaussChart_shortest p.val.1 p.val.2 p.property
  rw [chartMinimum_eq _ (a,b) hab (fun w hw => hm _ _ hw)]
  exact gaussChart_pos _ p.property _ _ hab

private theorem chartMinimum_basis (p : PositiveChart) :
    ∃ g : GaussBasis, chartValue p.val (gaussBasisColumns g).1 = chartMinimum p.val := by
  obtain ⟨g,r,w,t,hr,ht,he⟩ := gaussChart_normalized_basis p.val.1 p.val.2 p.property
  have h₀ : chartValue p.val (gaussBasisColumns g).1 = r := by
    simpa [gaussBasisColumns, chartValue, gaussChart] using he 1 0
  have hne : (gaussBasisColumns g).1 ≠ (0,0) := by
    intro e
    rw [e] at h₀
    exact hr.ne' (by simpa [chartValue, gaussChart] using h₀.symm)
  refine ⟨g,(chartMinimum_eq _ _ ((gaussPair_ne _).mp hne) fun v hv => ?_).symm⟩
  rw [h₀]
  let v' := basisAct g⁻¹ v
  have hv' : v'.1 ≠ 0 ∨ v'.2 ≠ 0 :=
    (gaussPair_ne v').mp (basisAct_ne _ ((gaussPair_ne v).mpr hv))
  have he' : chartValue p.val (basisAct g v') = r * gaussChart w t v'.1 v'.2 :=
    he v'.1 v'.2
  have hv'' : basisAct g v' = v := by simpa [v'] using basisAct_inv g⁻¹ v
  rw [hv''] at he'
  rw [he']
  calc
    r = r * 1 := (mul_one r).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left ((gaussChart_normalized_iff _ _).2 ht _ _ hv') hr.le

private def chartFirst (g : GaussBasis) : GaussPair := (gaussBasisColumns g).1
private abbrev ShortComplete := Set.range chartFirst

private def chartBasis (v : ShortComplete) : GaussBasis := v.property.choose

private theorem chartBasis_first (v : ShortComplete) : chartFirst (chartBasis v) = v.val :=
  v.property.choose_spec

private def chartDomain (v : ShortComplete) : Set (PositiveChart × ℝ) :=
  {p | chartValue p.1.val v.val = chartMinimum p.1.val}

private theorem chartDomain_closed (v : ShortComplete) : IsClosed (chartDomain v) := by
  have hmin : Continuous (fun p : PositiveChart => chartMinimum p.val) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (chartMinimum_continuousAt p.val p.property).comp continuous_subtype_val.continuousAt
  exact isClosed_eq ((chartValue_continuous v.val).comp (continuous_subtype_val.comp continuous_fst))
    (hmin.comp continuous_fst)

private theorem chartDomain_cover : ⋃ v, chartDomain v = univ := by
  apply eq_univ_of_forall
  intro p
  obtain ⟨g,hg⟩ := chartMinimum_basis p.1
  exact mem_iUnion.mpr ⟨⟨chartFirst g,mem_range_self g⟩,hg⟩

private theorem chartDomain_locallyFinite : LocallyFinite chartDomain := by
  intro p
  obtain ⟨S,hS⟩ := chartValue_locally_finite p.1.val p.1.property
  have he : ∀ᶠ q : PositiveChart × ℝ in 𝓝 p,
      ∀ v, chartValue q.1.val v ≤ 1 → v ∈ S :=
    (continuous_subtype_val.comp continuous_fst).continuousAt.tendsto.eventually hS
  refine ⟨{q | ∀ v, chartValue q.1.val v ≤ 1 → v ∈ S}, he, ?_⟩
  apply (S.finite_toSet.preimage Subtype.val_injective.injOn).subset
  intro v hv
  obtain ⟨q,hq₁,hq₂⟩ := hv
  exact hq₂ v.val (hq₁.trans_le (chartMinimum_le_one q.1))

private def chartBasisZ (g : GaussBasis) (p : PositiveChart) : ℂ :=
  gaussChartBasisZ g p.val.1 p.val.2

private def chartBasisT (g : GaussBasis) (p : PositiveChart) : ℝ :=
  p.val.2 / (chartValue p.val (chartFirst g))^2

private theorem chartFirst_ne (g : GaussBasis) : chartFirst g ≠ (0,0) := by
  have he : chartFirst g = basisAct g (1,0) := by simp [chartFirst, gaussBasisColumns, basisAct]
  rw [he]
  exact basisAct_ne _ ((gaussPair_ne (1,0)).mpr (Or.inl one_ne_zero))

private theorem chartBasis_pos (g : GaussBasis) (p : PositiveChart) :
    0 < chartValue p.val (chartFirst g) :=
  gaussChart_pos p.val.1 p.property _ _ ((gaussPair_ne _).mp (chartFirst_ne g))

private theorem chartBasisZ_continuous (g : GaussBasis) : Continuous (chartBasisZ g) := by
  unfold chartBasisZ gaussChartBasisZ
  dsimp only
  have hp : Continuous (fun p : PositiveChart => p.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have ht : Continuous (fun p : PositiveChart => p.val.2) :=
    continuous_snd.comp continuous_subtype_val
  have hv : Continuous (fun p : PositiveChart => chartValue p.val (chartFirst g)) :=
    (chartValue_continuous _).comp continuous_subtype_val
  apply Continuous.div _ _ (fun p => Complex.ofReal_ne_zero.mpr (chartBasis_pos g p).ne')
  · fun_prop
  · exact Complex.continuous_ofReal.comp hv

private theorem chartBasisT_continuous (g : GaussBasis) : Continuous (chartBasisT g) := by
  unfold chartBasisT
  apply Continuous.div (continuous_snd.comp continuous_subtype_val)
    (((chartValue_continuous _).comp continuous_subtype_val).pow 2)
  exact fun p => pow_ne_zero _ (chartBasis_pos g p).ne'

private theorem chartBasis_value (g : GaussBasis) (p : PositiveChart) (v : GaussPair) :
    chartValue p.val (basisAct g v) / chartValue p.val (chartFirst g) =
      chartValue (chartBasisZ g p, chartBasisT g p) v :=
  gaussChart_change_explicit g p.val.1 p.val.2 (chartBasis_pos g p).ne' v.1 v.2

private theorem chartBasis_threshold_of_minimal (p : PositiveChart) (g : GaussBasis)
    (hp : chartValue p.val (chartFirst g) = chartMinimum p.val) :
    gaussThreshold (chartBasisZ g p) ≤ chartBasisT g p := by
  apply (gaussChart_normalized_iff _ _).1
  intro a b hab
  change 1 ≤ chartValue (chartBasisZ g p, chartBasisT g p) (a,b)
  rw [← chartBasis_value]
  apply (le_div_iff₀ (chartBasis_pos _ _)).2
  rw [one_mul, hp]
  exact chartMinimum_lower _ (basisAct_ne _ ((gaussPair_ne (a,b)).mpr hab))

private theorem chartBasis_threshold (p : PositiveChart × ℝ) (v : ShortComplete)
    (hp : p ∈ chartDomain v) :
    gaussThreshold (chartBasisZ (chartBasis v) p.1) ≤ chartBasisT (chartBasis v) p.1 :=
  chartBasis_threshold_of_minimal _ _ ((congrArg (chartValue p.1.val) (chartBasis_first v)).trans hp)

private def chartLocal (g : GaussBasis) (p : PositiveChart × ℝ) (v : GaussPair) : ℝ :=
  chartValue (chartBasisZ g p.1, gaussChartHomotopy (chartBasisZ g p.1) (chartBasisT g p.1) p.2)
    (basisAct g⁻¹ v)

private theorem chartLocal_continuous (g : GaussBasis) : Continuous (chartLocal g) := by
  apply continuous_pi (fun v => ?_)
  exact (chartValue_continuous (basisAct g⁻¹ v)).comp
    (((chartBasisZ_continuous g).comp continuous_fst).prodMk
      (gaussChartHomotopy_continuous.comp
        (((chartBasisZ_continuous g).comp continuous_fst).prodMk
          (((chartBasisT_continuous g).comp continuous_fst).prodMk continuous_snd))))

private theorem chartLocal_overlap_basis (p : PositiveChart × ℝ) (g h : GaussBasis)
    (hg : chartValue p.1.val (chartFirst g) = chartMinimum p.1.val)
    (hh : chartValue p.1.val (chartFirst h) = chartMinimum p.1.val) :
    chartLocal g p = chartLocal h p := by
  have hr := hg.trans hh.symm
  have hchange (a b : GaussianInt) :
      chartValue (chartBasisZ g p.1, chartBasisT g p.1) (basisAct (g⁻¹*h) (a,b)) =
      chartValue (chartBasisZ h p.1, chartBasisT h p.1) (a,b) := by
    rw [← chartBasis_value, ← chartBasis_value, ← basisAct_mul, ← mul_assoc,
      mul_inv_cancel, one_mul, hr]
  funext x
  let y := basisAct h⁻¹ x
  have hy : basisAct (g⁻¹*h) y = basisAct g⁻¹ x := by
    rw [basisAct_mul, show basisAct h y = x by simpa [y] using basisAct_inv h⁻¹ x]
  have e := gaussChartHomotopy_basis_independent (g⁻¹*h)
    (chartBasis_threshold_of_minimal _ _ hg) (chartBasis_threshold_of_minimal _ _ hh)
    hchange p.2 y.1 y.2
  change chartValue (chartBasisZ g p.1, _) (basisAct (g⁻¹*h) y) =
    chartValue (chartBasisZ h p.1, _) y at e
  rw [hy] at e
  exact e

private theorem chartLocal_overlap (p : PositiveChart × ℝ) (v w : ShortComplete)
    (hv : p ∈ chartDomain v) (hw : p ∈ chartDomain w) :
    chartLocal (chartBasis v) p = chartLocal (chartBasis w) p :=
  chartLocal_overlap_basis p _ _
    ((congrArg (chartValue p.1.val) (chartBasis_first v)).trans hv)
    ((congrArg (chartValue p.1.val) (chartBasis_first w)).trans hw)

private theorem chartDomain_witness (p : PositiveChart × ℝ) : ∃ v, p ∈ chartDomain v := by
  have hp : p ∈ ⋃ v, chartDomain v := by rw [chartDomain_cover]; trivial
  exact mem_iUnion.mp hp

private def chartDef (p : PositiveChart × ℝ) : GaussPair → ℝ :=
  chartLocal (chartBasis (chartDomain_witness p).choose) p

private theorem chartDef_eq (p : PositiveChart × ℝ) (v : ShortComplete)
    (hv : p ∈ chartDomain v) :
    chartDef p = chartLocal (chartBasis v) p :=
  chartLocal_overlap p _ _ (chartDomain_witness p).choose_spec hv

private theorem chartDef_continuous : Continuous chartDef := by
  apply chartDomain_locallyFinite.continuous chartDomain_cover chartDomain_closed
  intro v
  exact (chartLocal_continuous (chartBasis v)).continuousOn.congr
    (fun p hp => chartDef_eq p v hp)

private def normalizedValue (p : PositiveChart) (v : GaussPair) : ℝ :=
  chartValue p.val v / chartMinimum p.val

private theorem normalizedValue_continuous : Continuous normalizedValue := by
  apply continuous_pi
  intro v
  apply Continuous.div ((chartValue_continuous v).comp continuous_subtype_val)
    (continuous_iff_continuousAt.mpr fun p =>
      (chartMinimum_continuousAt p.val p.property).comp continuous_subtype_val.continuousAt)
  exact fun p => (chartMinimum_pos p).ne'

private theorem chartDef_zero (p : PositiveChart) : chartDef (p,0) = normalizedValue p := by
  let v := (chartDomain_witness (p,0)).choose
  have hv : (p,0) ∈ chartDomain v := (chartDomain_witness (p,0)).choose_spec
  funext x
  rw [chartDef_eq (p,0) v hv]
  change chartValue (chartBasisZ (chartBasis v) p, gaussChartHomotopy _ _ 0)
    (basisAct (chartBasis v)⁻¹ x) = _
  rw [(gaussChartHomotopy_endpoints _ _).1, ← chartBasis_value, ← basisAct_mul, mul_inv_cancel,
    basisAct_one, chartBasis_first, hv]
  rfl

private theorem chartBasisT_pos (g : GaussBasis) (p : PositiveChart) :
    0 < chartBasisT g p :=
  div_pos p.property (pow_pos (chartBasis_pos g p) 2)

private theorem chartPull_normalized (r : PositiveChart) (g : GaussBasis)
    (hmin : gaussThreshold r.val.1 ≤ r.val.2) :
    ∃ q : PositiveChart, (chartValue r.val ∘ basisAct g⁻¹) = normalizedValue q := by
  let q : PositiveChart := ⟨(chartBasisZ g⁻¹ r, chartBasisT g⁻¹ r), chartBasisT_pos _ _⟩
  have hm (x : GaussPair) (hx : x ≠ (0,0)) : 1 ≤ chartValue r.val (basisAct g⁻¹ x) :=
    (gaussChart_normalized_iff _ _).2 hmin _ _ ((gaussPair_ne _).mp (basisAct_ne _ hx))
  have h₀ : chartValue r.val (basisAct g⁻¹ (chartFirst g)) = 1 := by
    have ef : chartFirst g = basisAct g (1,0) := by simp [chartFirst, gaussBasisColumns, basisAct]
    rw [ef, basisAct_inv]
    simp [chartValue, gaussChart]
  have hpos := chartBasis_pos g⁻¹ r
  have hpull (x : GaussPair) :
      chartValue r.val (basisAct g⁻¹ x) / chartValue r.val (chartFirst g⁻¹) = chartValue q.val x :=
    chartBasis_value _ _ _
  have hq : chartMinimum q.val = 1 / chartValue r.val (chartFirst g⁻¹) := by
    calc
      _ = chartValue q.val (chartFirst g) :=
        chartMinimum_eq _ _ ((gaussPair_ne _).mp (chartFirst_ne g)) fun x hx => by
          rw [← hpull, ← hpull, h₀]
          exact div_le_div_of_nonneg_right (hm x ((gaussPair_ne _).mpr hx)) hpos.le
      _ = _ := by rw [← hpull, h₀]
  refine ⟨q,funext fun x => ?_⟩
  unfold normalizedValue Function.comp
  rw [← hpull, hq]
  field_simp [hpos.ne']

private theorem chartDef_hasChart (p : PositiveChart) (s : Set.Icc (0 : ℝ) 1) :
    ∃ q : PositiveChart, chartDef (p,s.val) = normalizedValue q := by
  let v := (chartDomain_witness (p,s.val)).choose
  let g := chartBasis v
  have hv : (p,s.val) ∈ chartDomain v := (chartDomain_witness (p,s.val)).choose_spec
  let w := chartBasisZ g p
  let t := gaussChartHomotopy w (chartBasisT g p) s.val
  have ht : gaussThreshold w ≤ t := (gaussChart_normalized_iff w t).1
    (gaussChartHomotopy_normalized _ _ _ (chartBasis_threshold (p,s.val) v hv) s.property)
  let r : PositiveChart := ⟨(w,t), (lt_of_lt_of_le (by linarith [(gaussThreshold_bounds w).1]) ht)⟩
  rw [chartDef_eq (p,s.val) v hv]
  exact chartPull_normalized r g ht

private def squareForm (z : ℂ) : GaussPair → ℝ :=
  chartValue (z, 1 - Complex.normSq z)

private def squarePull (g : GaussBasis) (z : ℂ) : GaussPair → ℝ :=
  squareForm z ∘ basisAct g⁻¹

private def SquareSpine : Set (GaussPair → ℝ) :=
  {Q | ∃ g : GaussBasis, ∃ z : ℂ, |z.re| ≤ 1/2 ∧ |z.im| ≤ 1/2 ∧ Q = squarePull g z}

private theorem gauss_residue_threshold (z : ℂ) (hr : |z.re| ≤ 1/2) (hi : |z.im| ≤ 1/2) :
    gaussThreshold z = 1 - Complex.normSq z := by
  have hp : ∀ a : GaussianInt, Complex.normSq z ≤ Complex.normSq (z - GaussianInt.toComplex a) := by
    intro a
    have hn (x : ℝ) (hx : |x| ≤ 1/2) (n : ℤ) : x*x ≤ (x-n)*(x-n) := by
      rw [abs_le] at hx
      rcases le_or_gt 0 n with h | h
      · rcases eq_or_lt_of_le h with hc | hc
        · simp [← hc]
        · have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
          nlinarith [mul_nonneg (show (0 : ℝ) ≤ n by positivity)
            (show (0 : ℝ) ≤ n - 2*x by linarith)]
      · have hn : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ (-1 : ℤ) by omega)
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ -(n : ℝ) by linarith)
          (show (0 : ℝ) ≤ 2*x-n by linarith)]
    have hre : (GaussianInt.toComplex a).re = (a.re : ℝ) := by
      rw [GaussianInt.toComplex_def]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
        zero_mul, mul_zero, sub_zero, add_zero]
    have him : (GaussianInt.toComplex a).im = (a.im : ℝ) := by
      rw [GaussianInt.toComplex_def]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
        zero_mul, mul_zero, mul_one, add_zero, zero_add]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hre, him]
    exact add_le_add (hn z.re hr a.re) (hn z.im hi a.im)
  unfold gaussThreshold
  congr 1
  apply le_antisymm
  · simpa using gaussResidue_min z 0
  · exact hp (gaussRound z)

private def chartShearSL (m : GaussianInt) : Matrix.SpecialLinearGroup (Fin 2) GaussianInt :=
  ⟨!![1,-m;0,1], by simp [Matrix.det_fin_two]⟩

private theorem chartDef_one_mem (p : PositiveChart) : chartDef (p,1) ∈ SquareSpine := by
  let v := (chartDomain_witness (p,1)).choose
  let g := chartBasis v
  have hv : (p,1) ∈ chartDomain v := (chartDomain_witness (p,1)).choose_spec
  obtain ⟨m,z,hr,hi,h⟩ := gaussChart_to_square (chartBasisZ g p)
  let h₁ : GaussBasis := Matrix.SpecialLinearGroup.toGL (chartShearSL m)
  refine ⟨g*h₁,z,hr,hi,funext fun x => ?_⟩
  rw [chartDef_eq (p,1) v hv]
  let y := basisAct (g*h₁)⁻¹ x
  have hy : basisAct h₁ y = basisAct g⁻¹ x := by
    dsimp only [y]
    rw [← basisAct_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
  change chartValue (chartBasisZ g p, gaussChartHomotopy _ _ 1) (basisAct g⁻¹ x) =
    squareForm z y
  rw [(gaussChartHomotopy_endpoints _ _).2, ← hy]
  change gaussChart (chartBasisZ g p) (gaussThreshold (chartBasisZ g p))
    (1*y.1 + (-m)*y.2) (0*y.1 + 1*y.2) = _
  simpa only [squareForm, chartValue, gaussChart, one_mul,zero_mul,zero_add,neg_mul,← sub_eq_add_neg] using h y.1 y.2

private theorem squareSpine_hasChart {Q : GaussPair → ℝ} (hQ : Q ∈ SquareSpine) :
    ∃ p : PositiveChart, Q = normalizedValue p := by
  obtain ⟨g,z,hr,hi,rfl⟩ := hQ
  let r : PositiveChart := ⟨(z,1-Complex.normSq z), by
    change 0 < 1 - Complex.normSq z
    rw [← gauss_residue_threshold z hr hi]
    linarith [(gaussThreshold_bounds z).1]⟩
  exact chartPull_normalized r g (le_of_eq (gauss_residue_threshold z hr hi))

private theorem chartFirst_is_basisAct (g : GaussBasis) : chartFirst g = basisAct g (1,0) := by
  simp [chartFirst, gaussBasisColumns, basisAct]

private theorem chartDef_fixed (p : PositiveChart) (s : ℝ)
    (hp : normalizedValue p ∈ SquareSpine) :
    chartDef (p,s) = normalizedValue p := by
  obtain ⟨g,z,hr,hi,hs⟩ := hp
  have hg : chartValue p.val (chartFirst g) = chartMinimum p.val := by
    have e := congrFun hs (chartFirst g)
    change chartValue p.val (chartFirst g) / chartMinimum p.val =
      squareForm z (basisAct g⁻¹ (chartFirst g)) at e
    rw [chartFirst_is_basisAct, basisAct_inv] at e
    have e' : chartValue p.val (chartFirst g) / chartMinimum p.val = 1 := by
      simpa [squareForm, chartValue, gaussChart, chartFirst_is_basisAct] using e
    exact (div_eq_iff (chartMinimum_pos p).ne').mp e' |>.trans (one_mul _)
  have hparams (a b : GaussianInt) :
      gaussChart (chartBasisZ g p) (chartBasisT g p) a b =
        gaussChart z (1 - Complex.normSq z) a b := by
    change chartValue (chartBasisZ g p, chartBasisT g p) (a,b) = squareForm z (a,b)
    rw [← chartBasis_value, hg]
    have h := congrFun hs (basisAct g (a,b))
    change _ = squareForm z (basisAct g⁻¹ (basisAct g (a,b))) at h
    rwa [basisAct_inv] at h
  obtain ⟨hz,ht⟩ := gaussChart_parameters hparams
  let v := (chartDomain_witness (p,s)).choose
  have hv : (p,s) ∈ chartDomain v := (chartDomain_witness (p,s)).choose_spec
  rw [chartDef_eq (p,s) v hv, chartLocal_overlap_basis (p,s) _ g
    ((congrArg (chartValue p.val) (chartBasis_first v)).trans hv) hg, hs]
  funext x
  change chartValue (chartBasisZ g p, gaussChartHomotopy (chartBasisZ g p) (chartBasisT g p) s)
    (basisAct g⁻¹ x) = squareForm z (basisAct g⁻¹ x)
  rw [hz,ht, ← gauss_residue_threshold z hr hi, gaussChartHomotopy_fixed, gauss_residue_threshold z hr hi]
  rfl

private def chartExtractZ (Q : GaussPair → ℝ) : ℂ :=
  let r := Q (1,0)
  let d := Q (0,1)
  ⟨(Q (1,1) - r - d) / (2*r), (Q (⟨0,1⟩,1) - r - d) / (2*r)⟩

private def chartExtractT (Q : GaussPair → ℝ) : ℝ :=
  Q (0,1) / Q (1,0) - Complex.normSq (chartExtractZ Q)

private theorem chartValue_samples (p : ℂ × ℝ) :
    chartValue p (1,0) = 1 ∧
    chartValue p (0,1) = Complex.normSq p.1 + p.2 ∧
    chartValue p (1,1) = 1 + 2*p.1.re + Complex.normSq p.1 + p.2 ∧
    chartValue p (⟨0,1⟩,1) = 1 + 2*p.1.im + Complex.normSq p.1 + p.2 := by
  have hI : GaussianInt.toComplex (⟨0,1⟩ : GaussianInt) = Complex.I := by
    norm_num [GaussianInt.toComplex_def']
  simp only [chartValue, gaussChart, map_one, map_zero, mul_one, mul_zero, add_zero,
    zero_add, Complex.normSq_one, Complex.normSq_zero, hI]
  refine ⟨trivial, trivial, ?_, ?_⟩ <;>
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im] <;> ring

private theorem chartExtractZ_normalized (p : PositiveChart) :
    chartExtractZ (normalizedValue p) = p.val.1 := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := chartValue_samples p.val
  have hm := (chartMinimum_pos p).ne'
  apply Complex.ext
  · simp only [chartExtractZ, normalizedValue, h₀,h₁,h₂]
    field_simp
    <;> ring
  · simp only [chartExtractZ, normalizedValue, h₀,h₁,h₃]
    field_simp
    <;> ring

private theorem chartExtractT_normalized (p : PositiveChart) :
    chartExtractT (normalizedValue p) = p.val.2 := by
  obtain ⟨h₀,h₁,_,_⟩ := chartValue_samples p.val
  have hm := (chartMinimum_pos p).ne'
  unfold chartExtractT
  rw [chartExtractZ_normalized]
  simp only [normalizedValue,h₀,h₁]
  field_simp
  <;> ring

private abbrev NormalizedForms := Set.range normalizedValue

private def formChart (Q : NormalizedForms) : PositiveChart :=
  ⟨(chartExtractZ Q.val, chartExtractT Q.val), by
    obtain ⟨p,hp⟩ := Q.property
    rw [← hp,chartExtractT_normalized]
    exact p.property⟩

private theorem formChart_inverse (Q : NormalizedForms) : normalizedValue (formChart Q) = Q.val := by
  obtain ⟨p,hp⟩ := Q.property
  have he : formChart Q = p := by
    apply Subtype.ext
    change (chartExtractZ Q.val,chartExtractT Q.val) = p.val
    rw [← hp,chartExtractZ_normalized,chartExtractT_normalized]
  rw [he,hp]

private theorem formChart_continuous : Continuous formChart := by
  have he (v : GaussPair) : Continuous (fun Q : NormalizedForms => Q.val v) :=
    (continuous_apply v).comp continuous_subtype_val
  have hp (Q : NormalizedForms) : Q.val (1,0) ≠ 0 := by
    obtain ⟨p,h⟩ := Q.property
    rw [← h]
    unfold normalizedValue
    rw [(chartValue_samples p.val).1]
    exact div_ne_zero one_ne_zero (chartMinimum_pos p).ne'
  have hh (Q : NormalizedForms) : 2 * Q.val (1,0) ≠ 0 := mul_ne_zero (by norm_num) (hp Q)
  have hden : Continuous (fun Q : NormalizedForms => 2 * Q.val (1,0)) :=
    continuous_const.mul (he _)
  have hZ : Continuous (fun Q : NormalizedForms => chartExtractZ Q.val) := by
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((((he (1,1)).sub (he (1,0))).sub (he (0,1))).div hden hh |>.prodMk
        ((((he (⟨0,1⟩,1)).sub (he (1,0))).sub (he (0,1))).div hden hh))
  have hT : Continuous (fun Q : NormalizedForms => chartExtractT Q.val) :=
    ((he _).div (he _) hp).sub (Complex.continuous_normSq.comp hZ)
  exact (hZ.prodMk hT).subtype_mk _

private def squareRetract (Q : NormalizedForms) : SquareSpine :=
  ⟨chartDef (formChart Q,1),chartDef_one_mem _⟩

private theorem squareRetract_continuous : Continuous squareRetract :=
  (chartDef_continuous.comp (formChart_continuous.prodMk continuous_const)).subtype_mk _

private def squareInclude (Q : SquareSpine) : NormalizedForms :=
  ⟨Q.val, by
    obtain ⟨p,h⟩ := squareSpine_hasChart Q.property
    exact ⟨p,h.symm⟩⟩

private theorem squareRetract_fixes (Q : SquareSpine) : squareRetract (squareInclude Q) = Q := by
  apply Subtype.ext
  change chartDef (formChart (squareInclude Q),1) = Q.val
  have h := formChart_inverse (squareInclude Q)
  rw [chartDef_fixed _ _ (h ▸ Q.property),h]
  rfl

private def formDeformation (x : NormalizedForms × Set.Icc (0 : ℝ) 1) : NormalizedForms :=
  ⟨chartDef (formChart x.1,x.2.val), by
    obtain ⟨q,h⟩ := chartDef_hasChart (formChart x.1) x.2
    exact ⟨q,h.symm⟩⟩

private theorem formDeformation_continuous : Continuous formDeformation :=
  (chartDef_continuous.comp ((formChart_continuous.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _

private theorem formDeformation_zero (Q : NormalizedForms) :
    formDeformation (Q,⟨0,by norm_num⟩) = Q := by
  apply Subtype.ext
  change chartDef (formChart Q,0) = Q.val
  rw [chartDef_zero,formChart_inverse]

private theorem formDeformation_one (Q : NormalizedForms) :
    formDeformation (Q,⟨1,by norm_num⟩) = squareInclude (squareRetract Q) := rfl

private theorem formDeformation_fixed (Q : SquareSpine) (s : Set.Icc (0 : ℝ) 1) :
    formDeformation (squareInclude Q,s) = squareInclude Q := by
  apply Subtype.ext
  change chartDef (formChart (squareInclude Q),s.val) = Q.val
  have h := formChart_inverse (squareInclude Q)
  rw [chartDef_fixed _ _ (h ▸ Q.property),h]
  rfl

private def spineContract (x : SquareSpine × Set.Icc (0 : ℝ) 1) : SquareSpine :=
  let p := formChart (squareInclude x.1)
  let s := x.2.val
  let q : PositiveChart := ⟨((1-s) • p.val.1, (1-s)*p.val.2+s), by
    by_cases hs : s = 0
    · simpa [hs] using p.property
    · have hpos : 0 < s := lt_of_le_of_ne x.2.property.1 (Ne.symm hs)
      have hp : 0 ≤ (1-s)*p.val.2 :=
        mul_nonneg (sub_nonneg.mpr x.2.property.2) p.property.le
      exact add_pos_of_nonneg_of_pos hp hpos⟩
  ⟨chartDef (q,1),chartDef_one_mem q⟩

private theorem spineContract_continuous : Continuous spineContract := by
  have hp : Continuous (fun x : SquareSpine × Set.Icc (0 : ℝ) 1 =>
      (formChart (squareInclude x.1)).val) :=
    continuous_subtype_val.comp (formChart_continuous.comp
      ((continuous_subtype_val : Continuous (Subtype.val : SquareSpine → _)).subtype_mk _ |>.comp
        continuous_fst))
  have hs : Continuous (fun x : SquareSpine × Set.Icc (0 : ℝ) 1 => x.2.val) :=
    continuous_subtype_val.comp continuous_snd
  apply Continuous.subtype_mk
  apply chartDef_continuous.comp
  refine Continuous.prodMk ?_ continuous_const
  exact (((continuous_const.sub hs).smul hp.fst).prodMk
    (((continuous_const.sub hs).mul hp.snd).add hs)).subtype_mk _

private theorem spineContract_zero (Q : SquareSpine) :
    spineContract (Q,⟨0,by norm_num⟩) = Q := by
  apply Subtype.ext
  change chartDef (⟨((1-0 : ℝ) • _, (1-0 : ℝ)*_+0),_⟩,1) = Q.val
  have he : (⟨((1-0 : ℝ) • (formChart (squareInclude Q)).val.1,
      (1-0 : ℝ)*(formChart (squareInclude Q)).val.2+0),by
        simpa using (formChart (squareInclude Q)).property⟩ : PositiveChart) =
      formChart (squareInclude Q) := by
    apply Subtype.ext
    simp
  rw [he]
  exact congrArg Subtype.val (squareRetract_fixes Q)

private theorem spineContract_one (Q : SquareSpine) :
    spineContract (Q,⟨1,by norm_num⟩) =
      ⟨chartDef (⟨(0,1),zero_lt_one⟩,1),chartDef_one_mem ⟨(0,1),zero_lt_one⟩⟩ := by
  apply Subtype.ext
  change chartDef (⟨((1-1 : ℝ) • _, (1-1 : ℝ)*_+1),_⟩,1) =
    chartDef (⟨(0,1),zero_lt_one⟩,1)
  congr 1
  apply Prod.ext
  · apply Subtype.ext
    simp
  · rfl
private def gaussC (a : GaussianInt) : ℂ := (a.re : ℂ) + a.im * Complex.I

private def gaussNormS (a : GaussianInt) : ℝ := (a.re : ℝ)^2 + (a.im : ℝ)^2

private theorem normSq_gaussC (a : GaussianInt) :
    Complex.normSq (gaussC a) = gaussNormS a := by
  simp [gaussC, gaussNormS, Complex.normSq_apply, pow_two]

private theorem gaussNormS_eq_zero (a : GaussianInt) : gaussNormS a = 0 ↔ a = 0 := by
  constructor
  · intro h
    apply Zsqrtd.ext
    · change a.re = 0
      have : (a.re : ℝ) = 0 := by
        unfold gaussNormS at h
        nlinarith [sq_nonneg (a.im : ℝ)]
      exact_mod_cast this
    · change a.im = 0
      have : (a.im : ℝ) = 0 := by
        unfold gaussNormS at h
        nlinarith [sq_nonneg (a.re : ℝ)]
      exact_mod_cast this
  · rintro rfl
    simp [gaussNormS]

private theorem gaussNormS_one_or_two (a : GaussianInt) (ha : a ≠ 0) :
    gaussNormS a = 1 ∨ 2 ≤ gaussNormS a := by
  have hpos : 0 < gaussNormS a := lt_of_le_of_ne
    (by unfold gaussNormS; positivity) (Ne.symm (mt (gaussNormS_eq_zero a).1 ha))
  have hzn : 0 < a.re^2 + a.im^2 := by
    unfold gaussNormS at hpos
    exact_mod_cast hpos
  rcases show a.re^2 + a.im^2 = 1 ∨ 2 ≤ a.re^2 + a.im^2 by omega with h | h
  · left
    unfold gaussNormS
    exact_mod_cast h
  · right
    unfold gaussNormS
    exact_mod_cast h

private theorem normSq_one_coord (w : GaussianInt) (hw : gaussNormS w = 1) :
    w.re = 0 ∧ (w.im = 1 ∨ w.im = -1) ∨ w.im = 0 ∧ (w.re = 1 ∨ w.re = -1) := by
  have hw' : w.re^2 + w.im^2 = 1 := by
    unfold gaussNormS at hw
    exact_mod_cast hw
  have hr₀ : -1 ≤ w.re := by nlinarith [sq_nonneg w.im]
  have hr₁ : w.re ≤ 1 := by nlinarith [sq_nonneg w.im]
  have hi₀ : -1 ≤ w.im := by nlinarith [sq_nonneg w.re]
  have hi₁ : w.im ≤ 1 := by nlinarith [sq_nonneg w.re]
  interval_cases w.re <;> interval_cases w.im <;> norm_num at *

private def gaussHermitian (z : ℂ) (a b : GaussianInt) : ℝ :=
  gaussNormS a + gaussNormS b + 2 * (z * starRingEnd ℂ (gaussC a) * gaussC b).re

private theorem gaussSquare_cross_bound (z : ℂ) (hzr : |z.re| ≤ 1/2)
    (hzi : |z.im| ≤ 1/2) (a b : GaussianInt) :
    2 * (z * starRingEnd ℂ (gaussC a) * gaussC b).re ^ 2 ≤ gaussNormS a * gaussNormS b := by
  have hz : Complex.normSq z ≤ 1/2 := by
    have hr := (abs_le.mp hzr)
    have hi := (abs_le.mp hzi)
    rw [Complex.normSq_apply]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hr.1),
      mul_nonneg (sub_nonneg.mpr hi.2) (sub_nonneg.mpr hi.1)]
  let t := (z * starRingEnd ℂ (gaussC a) * gaussC b).re
  have hnormA : 0 ≤ gaussNormS a := by unfold gaussNormS; positivity
  have hnormB : 0 ≤ gaussNormS b := by unfold gaussNormS; positivity
  change 2 * t^2 ≤ gaussNormS a * gaussNormS b
  have h1 : t^2 ≤ Complex.normSq (z * starRingEnd ℂ (gaussC a) * gaussC b) := by
    rw [Complex.normSq_apply]
    dsimp [t]
    nlinarith [sq_nonneg ((z * starRingEnd ℂ (gaussC a) * gaussC b).im)]
  rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_conj, normSq_gaussC,
    normSq_gaussC] at h1
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hz hnormA) hnormB
  linarith

-- Matrix [[1, z], [conj z, 1]] has minimum one on the Gaussian lattice for
-- every point of the closed square max(abs(Re z), abs(Im z)) ≤ 1/2.
private theorem gaussHermitian_one_le (z : ℂ) (hzr : |z.re| ≤ 1/2)
    (hzi : |z.im| ≤ 1/2) (a b : GaussianInt) (hab : a ≠ 0 ∨ b ≠ 0) :
    1 ≤ gaussHermitian z a b := by
  have larger (x y t : ℝ) (hx : 2 ≤ x) (hy : 0 ≤ y) (ht : 2 * t^2 ≤ x * y) :
      1 ≤ x + y + 2*t := by
    by_contra! h
    have hxy : 0 ≤ x+y-1 := by linarith
    have htt : (x+y-1)^2 < (2*t)^2 := by
      nlinarith [mul_pos (show 0 < -(2*t) - (x+y-1) by linarith)
        (show 0 < -(2*t) + (x+y-1) by linarith)]
    nlinarith [sq_nonneg (x-1), sq_nonneg (y-1), mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x by linarith)]
  let t := (z * starRingEnd ℂ (gaussC a) * gaussC b).re
  have hnormA : 0 ≤ gaussNormS a := by unfold gaussNormS; positivity
  have hnormB : 0 ≤ gaussNormS b := by unfold gaussNormS; positivity
  have ht : 2 * t^2 ≤ gaussNormS a * gaussNormS b := gaussSquare_cross_bound z hzr hzi a b
  change 1 ≤ gaussNormS a + gaussNormS b + 2*t
  by_cases ha : a = 0
  · subst a
    have hb := hab.resolve_left (not_not_intro rfl)
    have htzero : t = 0 := by simp [t, gaussC]
    rw [htzero, (gaussNormS_eq_zero 0).2 rfl]
    rcases gaussNormS_one_or_two b hb with h | h <;> linarith
  by_cases hb : b = 0
  · subst b
    have htzero : t = 0 := by simp [t, gaussC]
    rw [htzero, (gaussNormS_eq_zero 0).2 rfl]
    rcases gaussNormS_one_or_two a ha with h | h <;> linarith
  rcases gaussNormS_one_or_two a ha with hA | hA
  · rcases gaussNormS_one_or_two b hb with hB | hB
    · rw [hA, hB]
      have hcoordA := normSq_one_coord a hA
      have hcoordB := normSq_one_coord b hB
      rcases hcoordA with ⟨har, hai | hai⟩ | ⟨hai, har | har⟩ <;>
        rcases hcoordB with ⟨hbr, hbi | hbi⟩ | ⟨hbi, hbr | hbr⟩ <;>
        simp [t, gaussC, har, hai, hbr, hbi, Complex.mul_re, Complex.mul_im] <;>
        linarith [(abs_le.mp hzr).1, (abs_le.mp hzr).2, (abs_le.mp hzi).1, (abs_le.mp hzi).2]
    · rw [add_comm (gaussNormS a) (gaussNormS b)]
      exact larger _ _ _ hB hnormA (by simpa [mul_comm] using ht)
  · exact larger _ _ _ hA hnormB ht

private theorem gaussHermitian_minimum_iff (z : ℂ) :
    (∀ a b : GaussianInt, a ≠ 0 ∨ b ≠ 0 → 1 ≤ gaussHermitian z a b) ↔
      |z.re| ≤ 1/2 ∧ |z.im| ≤ 1/2 := by
  constructor
  · intro h
    let i : GaussianInt := ⟨0, 1⟩
    let negi : GaussianInt := ⟨0, -1⟩
    have happ (b : GaussianInt) := h 1 b (Or.inl one_ne_zero)
    have hr₁ := happ 1
    have hr₂ := happ (-1)
    have hi₁ := happ i
    have hi₂ := happ negi
    simp [gaussHermitian, gaussNormS, gaussC, i, negi, Complex.mul_re, Complex.mul_im]
      at hr₁ hr₂ hi₁ hi₂
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  · rintro ⟨hre, him⟩ a b hab
    exact gaussHermitian_one_le z hre him a b hab

private theorem gaussHermitian_coercive (z : ℂ) (hzr : |z.re| ≤ 1/2)
    (hzi : |z.im| ≤ 1/2) (a b : GaussianInt) :
    (gaussNormS a + gaussNormS b) / 4 ≤ gaussHermitian z a b := by
  have h := gaussSquare_cross_bound z hzr hzi a b
  let t := (z * starRingEnd ℂ (gaussC a) * gaussC b).re
  let x := gaussNormS a
  let y := gaussNormS b
  change 2 * t^2 ≤ x * y at h
  change (x + y) / 4 ≤ x + y + 2*t
  have hxy : 0 ≤ x + y := by dsimp [x,y,gaussNormS]; positivity
  by_contra! hlt
  have h₁ : 0 < -t - 3 * (x+y) / 8 := by linarith
  have h₂ : 0 < -t + 3 * (x+y) / 8 := by linarith
  nlinarith [mul_pos h₁ h₂, sq_nonneg (x-y), sq_nonneg (x+y)]

private theorem gaussHermitian_small_coords (z : ℂ) (hzr : |z.re| ≤ 1/2)
    (hzi : |z.im| ≤ 1/2) {a b : GaussianInt} (h : gaussHermitian z a b ≤ 1) :
    a.re ∈ Set.Icc (-2 : ℤ) 2 ∧ a.im ∈ Set.Icc (-2 : ℤ) 2 ∧
    b.re ∈ Set.Icc (-2 : ℤ) 2 ∧ b.im ∈ Set.Icc (-2 : ℤ) 2 := by
  have hsum : gaussNormS a + gaussNormS b ≤ 4 := by
    linarith [(gaussHermitian_coercive z hzr hzi a b).trans h]
  have coord (x : ℤ) (hx : (x : ℝ)^2 ≤ 4) : x ∈ Set.Icc (-2 : ℤ) 2 := by
    constructor
    · exact_mod_cast (show (-2 : ℝ) ≤ (x : ℝ) by nlinarith)
    · exact_mod_cast (show (x : ℝ) ≤ (2 : ℝ) by nlinarith)
  unfold gaussNormS at hsum
  refine ⟨coord _ ?_, coord _ ?_, coord _ ?_, coord _ ?_⟩ <;>
    nlinarith [sq_nonneg (a.re : ℝ), sq_nonneg (a.im : ℝ), sq_nonneg (b.re : ℝ),
      sq_nonneg (b.im : ℝ)]

private def gaussUnitSquare : Set ℂ := {z | |z.re| ≤ 1/2 ∧ |z.im| ≤ 1/2}

private theorem gaussHermitian_mix (z w : ℂ) (r s : ℝ) (hrs : r+s=1)
    (a b : GaussianInt) :
    gaussHermitian (r • z + s • w) a b =
      r * gaussHermitian z a b + s * gaussHermitian w a b := by
  simp only [gaussHermitian, Complex.real_smul, add_mul, Complex.add_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero, zero_add]
  linear_combination -(gaussNormS a + gaussNormS b) * hrs

private theorem gaussSquare_commonShortBasis_extreme (a b c d : GaussianInt)
    (hab : a ≠ 0 ∨ b ≠ 0) (hcd : c ≠ 0 ∨ d ≠ 0) :
    IsExtreme ℝ gaussUnitSquare
      {z ∈ gaussUnitSquare | gaussHermitian z a b = 1 ∧ gaussHermitian z c d = 1} := by
  refine ⟨fun _ h => h.1, ?_⟩
  intro x hx y hy z hz hseg
  rcases hseg with ⟨r,s,hr,hs,hrs,rfl⟩
  have h (v w : GaussianInt) (hvw : v ≠ 0 ∨ w ≠ 0)
      (hzvw : gaussHermitian (r • x + s • y) v w = 1) :
      gaussHermitian x v w = 1 := by
    have hxvw := gaussHermitian_one_le x hx.1 hx.2 v w hvw
    have hyvw := gaussHermitian_one_le y hy.1 hy.2 v w hvw
    rw [gaussHermitian_mix x y r s hrs] at hzvw
    by_contra! hn
    have h₁ := mul_pos hr (sub_pos.mpr (lt_of_le_of_ne hxvw (Ne.symm hn)))
    have h₂ := mul_nonneg hs.le (sub_nonneg.mpr hyvw)
    linarith
  exact ⟨hx,h a b hab hz.2.1,h c d hcd hz.2.2⟩

private theorem gaussC_eq (a : GaussianInt) : gaussC a = GaussianInt.toComplex a := by
  exact (GaussianInt.toComplex_def a).symm

private theorem gaussHermitian_chart (z : ℂ) (a b : GaussianInt) :
    gaussHermitian z a b = gaussChart z (1 - Complex.normSq z) a b := by
  unfold gaussHermitian gaussChart
  change gaussNormS a + gaussNormS b + 2 * (z * star (gaussC a) * gaussC b).re = _
  rw [← normSq_gaussC a, ← normSq_gaussC b]
  simp only [gaussC_eq, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem gaussSquare_positive {z : ℂ} (hz : z ∈ gaussUnitSquare) :
    0 < 1 - Complex.normSq z := by
  obtain ⟨hr,hi⟩ := hz
  rw [abs_le] at hr hi
  unfold Complex.normSq
  change 0 < 1 - (z.re*z.re + z.im*z.im)
  nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hr.1),
    mul_nonneg (sub_nonneg.mpr hi.2) (sub_nonneg.mpr hi.1)]

private def gaussSquareTransition (g : GaussBasis) (z : ℂ) : Prop :=
  ∃ w ∈ gaussUnitSquare, ∀ a b : GaussianInt,
    gaussChart z (1 - Complex.normSq z)
      (g.val 0 0*a + g.val 0 1*b) (g.val 1 0*a + g.val 1 1*b) =
      gaussChart w (1 - Complex.normSq w) a b

private theorem gaussSquareTransition_iff (g : GaussBasis) {z : ℂ} (hz : z ∈ gaussUnitSquare) :
    gaussSquareTransition g z ↔
      gaussHermitian z (g.val 0 0) (g.val 1 0) = 1 ∧
      gaussHermitian z (g.val 0 1) (g.val 1 1) = 1 := by
  simp only [gaussHermitian_chart]
  constructor
  · rintro ⟨w, hw, he⟩
    constructor
    · simpa [gaussChart] using he 1 0
    · simpa [gaussChart] using he 0 1
  · rintro ⟨h₀,h₁⟩
    obtain ⟨w,he⟩ := gaussChart_change_normalized g z (1 - Complex.normSq z)
      (h₀.trans_ne one_ne_zero)
    rw [h₀] at he
    simp only [div_one, one_pow] at he
    have hw : 1 - Complex.normSq z = 1 - Complex.normSq w := by
      have h := he 0 1
      simp only [mul_zero, zero_add, mul_one] at h
      rw [h₁] at h
      simp [gaussChart] at h
      linarith
    conv at he =>
      intro a b
      rhs
      rw [hw]
    refine ⟨w, (gaussHermitian_minimum_iff w).1 ?_, he⟩
    intro a b hab
    rw [gaussHermitian_chart, ← he]
    rw [← gaussHermitian_chart]
    apply gaussHermitian_one_le z hz.1 hz.2
    by_contra! h
    have hpos := gaussChart_pos w (hw ▸ gaussSquare_positive hz) a b hab
    have he' := he a b
    rw [h.1, h.2] at he'
    simp only [gaussChart, map_zero, mul_zero, add_zero, Complex.normSq_zero] at he'
    exact hpos.ne' (by simpa only [gaussChart] using he'.symm)

private theorem gaussSquareTransition_extreme (g : GaussBasis) :
    IsExtreme ℝ gaussUnitSquare {z ∈ gaussUnitSquare | gaussSquareTransition g z} := by
  have hd := Matrix.GeneralLinearGroup.det_ne_zero g
  rw [Matrix.det_fin_two] at hd
  have h₀ : g.val 0 0 ≠ 0 ∨ g.val 1 0 ≠ 0 := by
    by_contra! h
    exact hd (by simp [h.1,h.2])
  have h₁ : g.val 0 1 ≠ 0 ∨ g.val 1 1 ≠ 0 := by
    by_contra! h
    exact hd (by simp [h.1,h.2])
  have he : {z ∈ gaussUnitSquare | gaussSquareTransition g z} =
      {z ∈ gaussUnitSquare | gaussHermitian z (g.val 0 0) (g.val 1 0) = 1 ∧
        gaussHermitian z (g.val 0 1) (g.val 1 1) = 1} := by
    ext z
    exact ⟨fun h => ⟨h.1,(gaussSquareTransition_iff g h.1).1 h.2⟩,
      fun h => ⟨h.1,(gaussSquareTransition_iff g h.1).2 h.2⟩⟩
  rw [he]
  exact gaussSquare_commonShortBasis_extreme _ _ _ _ h₀ h₁

private def squareCell (g : GaussBasis) : Set (GaussPair → ℝ) :=
  squarePull g '' gaussUnitSquare

private theorem squareSpine_eq_iUnion : SquareSpine = ⋃ g, squareCell g := by
  ext Q
  simp only [SquareSpine, squareCell, mem_setOf_eq, mem_iUnion, mem_image]
  constructor
  · rintro ⟨g,z,hr,hi,rfl⟩
    exact ⟨g,z,⟨hr,hi⟩,rfl⟩
  · rintro ⟨g,z,hz,rfl⟩
    exact ⟨g,z,hz.1,hz.2,rfl⟩

private theorem squarePull_continuous (g : GaussBasis) : Continuous (squarePull g) := by
  apply continuous_pi
  intro v
  exact (chartValue_continuous (basisAct g⁻¹ v)).comp
    (continuous_id.prodMk (continuous_const.sub Complex.continuous_normSq))

private theorem gaussUnitSquare_compact : IsCompact gaussUnitSquare := by
  have h : gaussUnitSquare =
      Complex.equivRealProdCLM ⁻¹'
        ((Set.Icc (-(1/2) : ℝ) (1/2)).prod (Set.Icc (-(1/2) : ℝ) (1/2))) := by
    ext z
    change (|z.re| ≤ 1/2 ∧ |z.im| ≤ 1/2) ↔
      (- (1/2) ≤ z.re ∧ z.re ≤ 1/2) ∧ (- (1/2) ≤ z.im ∧ z.im ≤ 1/2)
    simp only [abs_le]
  rw [h]
  exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
    (isCompact_Icc.prod isCompact_Icc)

private theorem squareCell_compact (g : GaussBasis) : IsCompact (squareCell g) :=
  gaussUnitSquare_compact.image (squarePull_continuous g)

private theorem squarePull_injective (g : GaussBasis) : Function.Injective (squarePull g) := by
  intro z w h
  apply (gaussChart_parameters (t := 1-Complex.normSq z) (t' := 1-Complex.normSq w) ?_).1
  intro a b
  have he := congrFun h (basisAct g (a,b))
  change squareForm z (basisAct g⁻¹ (basisAct g (a,b))) =
    squareForm w (basisAct g⁻¹ (basisAct g (a,b))) at he
  rw [basisAct_inv] at he
  exact he

private theorem squarePull_mix (g : GaussBasis) (z w : ℂ) (r s : ℝ) (hrs : r+s=1) :
    squarePull g (r • z + s • w) = r • squarePull g z + s • squarePull g w := by
  funext v
  change squareForm (r • z + s • w) (basisAct g⁻¹ v) =
    r * squareForm z (basisAct g⁻¹ v) + s * squareForm w (basisAct g⁻¹ v)
  simpa only [squareForm, chartValue, ← gaussHermitian_chart] using
    (gaussHermitian_mix z w r s hrs (basisAct g⁻¹ v).1 (basisAct g⁻¹ v).2)

private theorem gaussUnitSquare_convex : Convex ℝ gaussUnitSquare := by
  intro z hz w hw r s hr hs hrs
  obtain ⟨hzr,hzi⟩ := hz
  obtain ⟨hwr,hwi⟩ := hw
  rw [abs_le] at hzr hzi hwr hwi
  change |(r • z + s • w).re| ≤ 1/2 ∧ |(r • z + s • w).im| ≤ 1/2
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul, abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    nlinarith [mul_nonneg hr (sub_nonneg.mpr hzr.2), mul_nonneg hs (sub_nonneg.mpr hwr.2),
      mul_nonneg hr (sub_nonneg.mpr hzi.2), mul_nonneg hs (sub_nonneg.mpr hwi.2),
      mul_nonneg hr (sub_nonneg.mpr hzr.1), mul_nonneg hs (sub_nonneg.mpr hwr.1),
      mul_nonneg hr (sub_nonneg.mpr hzi.1), mul_nonneg hs (sub_nonneg.mpr hwi.1)]

private theorem squareCell_convex (g : GaussBasis) : Convex ℝ (squareCell g) := by
  rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ r s hr hs hrs
  exact ⟨r • z + s • w,gaussUnitSquare_convex hz hw hr hs hrs,squarePull_mix _ _ _ _ _ hrs⟩

private theorem squarePull_change_iff (g h : GaussBasis) (z : ℂ) :
    squarePull g z ∈ squareCell h ↔ gaussSquareTransition (g⁻¹*h) z := by
  constructor
  · rintro ⟨w,hw,he⟩
    refine ⟨w,hw,fun a b => ?_⟩
    have e := congrFun he (basisAct h (a,b))
    change squareForm w (basisAct h⁻¹ (basisAct h (a,b))) =
      squareForm z (basisAct g⁻¹ (basisAct h (a,b))) at e
    rw [basisAct_inv, ← basisAct_mul] at e
    exact e.symm
  · rintro ⟨w,hw,he⟩
    refine ⟨w,hw,funext fun v => ?_⟩
    have e := he (basisAct h⁻¹ v).1 (basisAct h⁻¹ v).2
    change squareForm z (basisAct (g⁻¹*h) (basisAct h⁻¹ v)) =
      squareForm w (basisAct h⁻¹ v) at e
    rw [← basisAct_mul, mul_assoc,mul_inv_cancel,mul_one] at e
    exact e.symm

private theorem squareCell_inter_extreme (g h : GaussBasis) :
    IsExtreme ℝ (squareCell g) (squareCell g ∩ squareCell h) := by
  refine ⟨inter_subset_left, ?_⟩
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ Q hQ ⟨r,s,hr,hs,hrs,e⟩
  have e' : squarePull g (r • a + s • b) = Q :=
    (squarePull_mix _ _ _ _ _ hrs).trans e
  have hmix : r • a + s • b ∈ gaussUnitSquare := gaussUnitSquare_convex ha hb hr.le hs.le hrs
  have he : r • a + s • b ∈ {z ∈ gaussUnitSquare | gaussSquareTransition (g⁻¹*h) z} :=
    ⟨hmix, (squarePull_change_iff g h _).mp (e'.symm ▸ hQ.2)⟩
  exact ⟨⟨a,ha,rfl⟩, (squarePull_change_iff g h _).mpr
    ((gaussSquareTransition_extreme (g⁻¹*h)).left_mem_of_mem_openSegment ha hb he
      ⟨r,s,hr,hs,hrs,rfl⟩).2⟩

private theorem squareCell_first (g : GaussBasis) {Q : GaussPair → ℝ}
    (hQ : Q ∈ squareCell g) : Q (gaussBasisColumns g).1 = 1 := by
  obtain ⟨z,hz,rfl⟩ := hQ
  change squareForm z (basisAct g⁻¹ (chartFirst g)) = 1
  rw [chartFirst_is_basisAct,basisAct_inv]
  exact (chartValue_samples _).1

private theorem squareCell_second (g : GaussBasis) {Q : GaussPair → ℝ}
    (hQ : Q ∈ squareCell g) : Q (gaussBasisColumns g).2 = 1 := by
  obtain ⟨z,hz,rfl⟩ := hQ
  have he : (gaussBasisColumns g).2 = basisAct g (0,1) := by
    simp [gaussBasisColumns,basisAct]
  change squareForm z (basisAct g⁻¹ (gaussBasisColumns g).2) = 1
  rw [he,basisAct_inv,squareForm,(chartValue_samples _).2.1]
  change Complex.normSq z + (1 - Complex.normSq z) = 1
  ring

private theorem squareCell_locallyFinite :
    LocallyFinite (fun g => (Subtype.val : NormalizedForms → _) ⁻¹' squareCell g) := by
  intro Q
  obtain ⟨S,hSf,hS⟩ := gaussMinimalBases_locally_finite
    (formChart Q).val (formChart Q).property
  have he : ∀ᶠ P : NormalizedForms in 𝓝 Q,
      ∀ g, chartValue (formChart P).val (gaussBasisColumns g).1 ≤ 1 →
        chartValue (formChart P).val (gaussBasisColumns g).2 ≤ 1 → g ∈ S :=
    ((continuous_subtype_val.comp formChart_continuous).continuousAt.tendsto).eventually hS
  refine ⟨{P | ∀ g, chartValue (formChart P).val (gaussBasisColumns g).1 ≤ 1 →
        chartValue (formChart P).val (gaussBasisColumns g).2 ≤ 1 → g ∈ S},he,hSf.subset ?_⟩
  intro g hg
  obtain ⟨P,hP₁,hP₂⟩ := hg
  have hQ : normalizedValue (formChart P) = P.val := formChart_inverse P
  have hm := chartMinimum_le_one (formChart P)
  have hle (v : GaussPair) (hv : P.val v = 1) :
      chartValue (formChart P).val v ≤ 1 := by
    rw [← hQ] at hv
    have hv' := (div_eq_iff (chartMinimum_pos (formChart P)).ne').1 hv
    simpa [one_mul] using hv'.le.trans (by simpa using hm)
  exact hP₂ g (hle _ (squareCell_first g hP₁)) (hle _ (squareCell_second g hP₁))


private abbrev GaussForm := GaussPair → ℝ

private def formPull (g : GaussBasis) (Q : GaussForm) : GaussForm :=
  fun v => Q (basisAct g⁻¹ v)

private theorem formPull_one (Q : GaussForm) : formPull 1 Q = Q := by
  funext v
  simp [formPull,basisAct_one]

private theorem formPull_mul (g h : GaussBasis) (Q : GaussForm) :
    formPull (g*h) Q = formPull g (formPull h Q) := by
  funext v
  simp [formPull, mul_inv_rev, basisAct_mul]

private def formPullLinear (g : GaussBasis) : GaussForm ≃ₗ[ℝ] GaussForm where
  toFun := formPull g
  invFun := formPull g⁻¹
  left_inv Q := by rw [← formPull_mul,inv_mul_cancel,formPull_one]
  right_inv Q := by rw [← formPull_mul,mul_inv_cancel,formPull_one]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem formPull_square (g h : GaussBasis) : formPull g '' squareCell h = squareCell (g*h) := by
  rw [squareCell,squareCell,Set.image_image]
  exact congrArg (fun f => f '' gaussUnitSquare) (funext fun z => (formPull_mul _ _ _).symm)

private theorem formPull_extreme (g : GaussBasis) {S T : Set GaussForm}
    (h : IsExtreme ℝ S T) : IsExtreme ℝ (formPull g '' S) (formPull g '' T) := by
  refine ⟨Set.image_mono h.subset, ?_⟩
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ _ ⟨c,hc,rfl⟩ ⟨r,s,hr,hs,hrs,he⟩
  refine ⟨a,h.left_mem_of_mem_openSegment ha hb hc ⟨r,s,hr,hs,hrs,?_⟩,rfl⟩
  apply (formPullLinear g).injective
  change (formPullLinear g) (r • a + s • b) = (formPullLinear g) c
  rw [map_add,map_smul,map_smul]
  exact he

private theorem formPull_convex (g : GaussBasis) {S : Set GaussForm} (h : Convex ℝ S) :
    Convex ℝ (formPull g '' S) := h.linear_image (formPullLinear g).toLinearMap

private def SpineFace :=
  {S : Set GaussForm // S.Nonempty ∧ Convex ℝ S ∧ ∃ g, IsExtreme ℝ (squareCell g) S}

private theorem spineFace_inter (a b : SpineFace) (h : (a.val ∩ b.val).Nonempty) :
    ∃ c : SpineFace, c.val = a.val ∩ b.val ∧ IsExtreme ℝ a.val c.val ∧
      IsExtreme ℝ b.val c.val := by
  obtain ⟨g,hg⟩ := a.property.2.2
  obtain ⟨i,hi⟩ := b.property.2.2
  have hleft : IsExtreme ℝ (squareCell g) (squareCell g ∩ squareCell i) :=
    squareCell_inter_extreme g i
  have hright : IsExtreme ℝ (squareCell i) (squareCell g ∩ squareCell i) := by
    rw [Set.inter_comm]
    exact squareCell_inter_extreme i g
  have hab : a.val ∩ b.val ⊆ squareCell g ∩ squareCell i :=
    Set.inter_subset_inter hg.subset hi.subset
  have hA : IsExtreme ℝ (squareCell g ∩ squareCell i) (a.val ∩ b.val) := by
    refine ⟨hab,?_⟩
    intro x hx y hy z hz hxyz
    exact ⟨hg.left_mem_of_mem_openSegment hx.1 hy.1 hz.1 hxyz,
      hi.left_mem_of_mem_openSegment hx.2 hy.2 hz.2 hxyz⟩
  exact ⟨⟨_,h,a.property.2.1.inter b.property.2.1, g,hleft.trans hA⟩, rfl,
    (hleft.trans hA).mono hg.subset Set.inter_subset_left,
    (hright.trans hA).mono hi.subset Set.inter_subset_right⟩

private def moveFace (g : GaussBasis) (a : SpineFace) : SpineFace :=
  ⟨formPull g '' a.val, a.property.1.image _, formPull_convex g a.property.2.1, by
    obtain ⟨h,hh⟩ := a.property.2.2
    exact ⟨g*h, formPull_square g h ▸ formPull_extreme g hh⟩⟩

private instance : MulAction GaussBasis SpineFace where
  smul := moveFace
  one_smul a := by
    apply Subtype.ext
    change formPull 1 '' a.val = a.val
    have he : formPull (1 : GaussBasis) = id := funext formPull_one
    rw [he,Set.image_id]
  mul_smul g h a := by
    apply Subtype.ext
    change formPull (g*h) '' a.val = formPull g '' (formPull h '' a.val)
    rw [Set.image_image]
    exact congrArg (fun f => f '' a.val) (funext (formPull_mul g h))

private theorem spineFace_finite_stabilizer (a : SpineFace) :
    Finite ↥(MulAction.stabilizer GaussBasis a) := by
  obtain ⟨g,hg⟩ := a.property.2.2
  obtain ⟨Q,hQ⟩ := a.property.1
  have hQ' : Q ∈ SquareSpine := by
    rw [squareSpine_eq_iUnion]
    exact Set.mem_iUnion.mpr ⟨g,hg.subset hQ⟩
  let P := squareInclude ⟨Q,hQ'⟩
  let S := {g | P ∈ (Subtype.val : NormalizedForms → _) ⁻¹' squareCell g}
  have hS : S.Finite := squareCell_locallyFinite.point_finite P
  letI := hS.to_subtype
  let f (h : MulAction.stabilizer GaussBasis a) : S :=
    ⟨h.val*g, show Q ∈ squareCell (h.val*g) from by
      have he : formPull h.val '' a.val = a.val := congrArg Subtype.val h.property
      rw [← formPull_square]
      exact (Set.image_mono hg.subset) (he.symm ▸ hQ)⟩
  apply Finite.of_injective f
  intro h k e
  exact Subtype.ext (mul_right_cancel (congrArg (fun t : S => t.val) e))


open Set
namespace RectangleFaces

def axis : Set ℝ := Set.Icc (-(1/2)) (1/2)
def box : Set (ℝ × ℝ) := axis ×ˢ axis

theorem lower_mem : -(1/2 : ℝ) ∈ axis := ⟨le_rfl, by norm_num⟩
theorem upper_mem : (1/2 : ℝ) ∈ axis := ⟨by norm_num,le_rfl⟩

theorem axis_cases {S : Set ℝ} (hs : S.Nonempty) (hc : Convex ℝ S)
    (he : IsExtreme ℝ axis S) :
    S = axis ∨ S = {-(1/2 : ℝ)} ∨ S = {(1/2 : ℝ)} := by
  have all (hl : -(1/2 : ℝ) ∈ S) (hr : (1/2 : ℝ) ∈ S) : S = axis := by
    refine he.subset.antisymm ?_
    intro x hx
    apply hc.segment_subset hl hr
    exact Icc_subset_segment hx
  by_cases h0 : -(1/2 : ℝ) ∈ S
  · by_cases h1 : (1/2 : ℝ) ∈ S
    · exact Or.inl (all h0 h1)
    right
    left
    refine Set.Subset.antisymm (fun x hx => ?_) (Set.singleton_subset_iff.mpr h0)
    apply Set.mem_singleton_iff.mpr
    by_contra heq
    obtain ⟨hl,hr⟩ := he.subset hx
    have ho : x ∈ openSegment ℝ (-(1/2 : ℝ)) (1/2) := by
      rw [openSegment_eq_Ioo (by norm_num : -(1/2 : ℝ) < 1/2)]
      exact ⟨lt_of_le_of_ne hl (Ne.symm heq), lt_of_le_of_ne hr (fun e => h1 (e ▸ hx))⟩
    exact h1 (he.right_mem_of_mem_openSegment lower_mem upper_mem hx ho)
  · right
    right
    have hone (x) (hx : x ∈ S) : x = (1/2 : ℝ) := by
      by_contra heq
      obtain ⟨hl,hr⟩ := he.subset hx
      have ho : x ∈ openSegment ℝ (-(1/2 : ℝ)) (1/2) := by
        rw [openSegment_eq_Ioo (by norm_num : -(1/2 : ℝ) < 1/2)]
        exact ⟨lt_of_le_of_ne hl (fun e => h0 (e.symm ▸ hx)), lt_of_le_of_ne hr heq⟩
      exact h0 (he.left_mem_of_mem_openSegment lower_mem upper_mem hx ho)
    obtain ⟨x,hx⟩ := hs
    exact Set.Subset.antisymm (fun _ hy => Set.mem_singleton_iff.mpr (hone _ hy))
      (Set.singleton_subset_iff.mpr (hone _ hx ▸ hx))

theorem fst_extreme {S : Set (ℝ × ℝ)} (h : IsExtreme ℝ box S) :
    IsExtreme ℝ axis (Prod.fst '' S) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact (h.subset hp).1
  · rintro x hx y hy z ⟨⟨z,t⟩,ht,rfl⟩ ⟨a,b,ha,hb,hab,he⟩
    have ht' : t ∈ axis := (h.subset ht).2
    have ho : (z,t) ∈ openSegment ℝ (x,t) (y,t) := ⟨a,b,ha,hb,hab,Prod.ext he ?_⟩
    · exact ⟨(x,t), h.left_mem_of_mem_openSegment ⟨hx,ht'⟩ ⟨hy,ht'⟩ ht ho,rfl⟩
    · change a*t + b*t = t
      rw [← add_mul,hab,one_mul]

theorem snd_extreme {S : Set (ℝ × ℝ)} (h : IsExtreme ℝ box S) :
    IsExtreme ℝ axis (Prod.snd '' S) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact (h.subset hp).2
  · rintro x hx y hy z ⟨⟨t,z⟩,ht,rfl⟩ ⟨a,b,ha,hb,hab,he⟩
    have ht' : t ∈ axis := (h.subset ht).1
    have ho : (t,z) ∈ openSegment ℝ (t,x) (t,y) := ⟨a,b,ha,hb,hab,Prod.ext ?_ he⟩
    · exact ⟨(t,x), h.left_mem_of_mem_openSegment ⟨ht',hx⟩ ⟨ht',hy⟩ ht ho,rfl⟩
    · change a*t + b*t = t
      rw [← add_mul,hab,one_mul]

theorem eq_prod {S : Set (ℝ × ℝ)} (h : IsExtreme ℝ box S) (hc : Convex ℝ S) :
    S = (Prod.fst '' S) ×ˢ (Prod.snd '' S) := by
  refine Set.Subset.antisymm (fun p hp => ⟨⟨p,hp,rfl⟩,⟨p,hp,rfl⟩⟩) ?_
  rintro ⟨x,y⟩ ⟨⟨⟨x,a⟩,ha,he⟩,⟨⟨b,y⟩,hb,hf⟩⟩
  change x = _ at he
  change y = _ at hf
  subst x
  subst y
  have hz : (1/2 : ℝ) • (x,a) + (1/2 : ℝ) • (b,y) ∈ S :=
    hc ha hb (by norm_num) (by norm_num) (by norm_num)
  have heq : (1/2 : ℝ) • (x,y) + (1/2 : ℝ) • (b,a) =
      (1/2 : ℝ) • (x,a) + (1/2 : ℝ) • (b,y) := by
    ext <;> simp [add_comm]
  have ho : (1/2 : ℝ) • (x,a) + (1/2 : ℝ) • (b,y) ∈ openSegment ℝ (x,y) (b,a) :=
    ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,heq⟩
  have hxy : (x,y) ∈ box := ⟨(h.subset ha).1,(h.subset hb).2⟩
  have hba : (b,a) ∈ box := ⟨(h.subset hb).1,(h.subset ha).2⟩
  exact h.left_mem_of_mem_openSegment hxy hba hz ho

open Classical in
def axisRank (S : Set ℝ) : ℕ := if S = axis then 1 else 0

theorem axisRank_le (S : Set ℝ) : axisRank S ≤ 1 := by
  unfold axisRank
  split <;> decide

theorem axisRank_lt_of_ssubset {S T : Set ℝ} (hS : S.Nonempty) (hTc : Convex ℝ T)
    (hTe : IsExtreme ℝ axis T) (h : S ⊂ T) : axisRank S < axisRank T := by
  classical
  have hT : T = axis := by
    rcases axis_cases (hS.mono h.le) hTc hTe with hT | hT | hT
    · exact hT
    all_goals
      exfalso
      obtain ⟨x,hx⟩ := hS
      have hx' := h.le hx
      rw [hT,Set.mem_singleton_iff] at hx'
      exact h.not_ge (hT ▸ Set.singleton_subset_iff.mpr (hx' ▸ hx))
  have hS' : S ≠ axis := fun hs => h.ne (hs.trans hT.symm)
  simp [axisRank,hS',hT]

def rank (S : Set (ℝ × ℝ)) : ℕ := axisRank (Prod.fst '' S) + axisRank (Prod.snd '' S)

theorem rank_le (S : Set (ℝ × ℝ)) : rank S ≤ 2 :=
  Nat.add_le_add (axisRank_le _) (axisRank_le _)

theorem rank_strict {S T : Set (ℝ × ℝ)} (hS : S.Nonempty) (hSc : Convex ℝ S)
    (hSe : IsExtreme ℝ box S) (hTc : Convex ℝ T) (hTe : IsExtreme ℝ box T)
    (hst : S ⊂ T) : rank S < rank T := by
  have he₁ : Convex ℝ (Prod.fst '' T) := hTc.linear_image (LinearMap.fst ℝ ℝ ℝ)
  have he₂ : Convex ℝ (Prod.snd '' T) := hTc.linear_image (LinearMap.snd ℝ ℝ ℝ)
  have hl₁ : Prod.fst '' S ⊆ Prod.fst '' T := Set.image_mono hst.le
  have hl₂ : Prod.snd '' S ⊆ Prod.snd '' T := Set.image_mono hst.le
  have hr₁ : axisRank (Prod.fst '' S) ≤ axisRank (Prod.fst '' T) := by
    by_cases e : Prod.fst '' S = Prod.fst '' T
    · rw [e]
    · exact (axisRank_lt_of_ssubset (hS.image _) he₁ (fst_extreme hTe) (hl₁.ssubset_of_ne e)).le
  have hr₂ : axisRank (Prod.snd '' S) ≤ axisRank (Prod.snd '' T) := by
    by_cases e : Prod.snd '' S = Prod.snd '' T
    · rw [e]
    · exact (axisRank_lt_of_ssubset (hS.image _) he₂ (snd_extreme hTe) (hl₂.ssubset_of_ne e)).le
  unfold rank
  by_cases e₁ : Prod.fst '' S = Prod.fst '' T
  · have e₂ : Prod.snd '' S ≠ Prod.snd '' T := by
      intro e₂
      exact hst.ne ((eq_prod hSe hSc).trans (by rw [e₁,e₂, ← eq_prod hTe hTc]))
    exact Nat.add_lt_add_of_le_of_lt hr₁
      (axisRank_lt_of_ssubset (hS.image _) he₂ (snd_extreme hTe) (hl₂.ssubset_of_ne e₂))
  · exact Nat.add_lt_add_of_lt_of_le
      (axisRank_lt_of_ssubset (hS.image _) he₁ (fst_extreme hTe) (hl₁.ssubset_of_ne e₁)) hr₂

end RectangleFaces


private def boxPull (g : GaussBasis) (x : ℝ × ℝ) : GaussForm :=
  squarePull g (Complex.equivRealProdCLM.symm x)

private theorem boxPull_continuous (g : GaussBasis) : Continuous (boxPull g) :=
  (squarePull_continuous g).comp Complex.equivRealProdCLM.symm.continuous

private theorem boxPull_injective (g : GaussBasis) : Function.Injective (boxPull g) :=
  (squarePull_injective g).comp Complex.equivRealProdCLM.symm.injective

private theorem boxPull_mix (g : GaussBasis) (x y : ℝ × ℝ) (r s : ℝ) (h : r+s=1) :
    boxPull g (r • x + s • y) = r • boxPull g x + s • boxPull g y := by
  simp only [boxPull,map_add,map_smul]
  exact squarePull_mix _ _ _ _ _ h

private theorem boxPull_box (g : GaussBasis) : boxPull g '' RectangleFaces.box = squareCell g := by
  unfold squareCell boxPull
  rw [← Set.image_image]
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨abs_le.mpr hx.1,abs_le.mpr hx.2⟩
  · intro z hz
    refine ⟨(z.re,z.im),⟨abs_le.mp hz.1,abs_le.mp hz.2⟩,?_⟩
    exact Complex.equivRealProdCLM.symm_apply_apply z

private theorem boxPull_image_preimage (g : GaussBasis) {S : Set GaussForm} (h : S ⊆ squareCell g) :
    boxPull g '' (boxPull g ⁻¹' S) = S :=
  Set.image_preimage_eq_of_subset (h.trans ((boxPull_box g).symm ▸ Set.image_subset_range _ _))

private theorem boxPull_preimage_convex (g : GaussBasis) {S : Set GaussForm}
    (h : Convex ℝ S) : Convex ℝ (boxPull g ⁻¹' S) := by
  intro x hx y hy r s hr hs hrs
  change boxPull g (r • x + s • y) ∈ S
  rw [boxPull_mix _ _ _ _ _ hrs]
  exact h hx hy hr hs hrs

private theorem boxPull_preimage_extreme (g : GaussBasis) {S : Set GaussForm}
    (h : IsExtreme ℝ (squareCell g) S) :
    IsExtreme ℝ RectangleFaces.box (boxPull g ⁻¹' S) := by
  refine ⟨?_,?_⟩
  · intro x hx
    have he : boxPull g x ∈ boxPull g '' RectangleFaces.box := (boxPull_box g).symm ▸ h.subset hx
    obtain ⟨y,hy,e⟩ := he
    exact (boxPull_injective _ e) ▸ hy
  · rintro x hx y hy z hz ⟨r,s,hr,hs,hrs,rfl⟩
    have hx' : boxPull g x ∈ squareCell g := (boxPull_box g) ▸ ⟨x,hx,rfl⟩
    have hy' : boxPull g y ∈ squareCell g := (boxPull_box g) ▸ ⟨y,hy,rfl⟩
    exact h.left_mem_of_mem_openSegment hx' hy' hz ⟨r,s,hr,hs,hrs,(boxPull_mix _ _ _ _ _ hrs).symm⟩

private theorem spineFace_extreme_in_square (a : SpineFace) (g : GaussBasis)
    (h : a.val ⊆ squareCell g) : IsExtreme ℝ (squareCell g) a.val := by
  obtain ⟨k,hk⟩ := a.property.2.2
  have h' : a.val ⊆ squareCell g ∩ squareCell k := fun _ e => ⟨h e,hk.subset e⟩
  exact (squareCell_inter_extreme g k).trans (hk.mono Set.inter_subset_right h')

private def axisFaces : Set (Set ℝ) :=
  {RectangleFaces.axis, {-(1/2 : ℝ)}, {(1/2 : ℝ)}}

private theorem axisFaces_finite : axisFaces.Finite := by
  unfold axisFaces
  exact Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _))

private theorem axisFaces_compact {S : Set ℝ} (h : S ∈ axisFaces) : IsCompact S := by
  simp only [axisFaces,Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl
  · exact isCompact_Icc
  · exact isCompact_singleton
  · exact isCompact_singleton

private theorem spineFace_chart (a : SpineFace) (g : GaussBasis) (hg : a.val ⊆ squareCell g) :
    ∃ S ∈ axisFaces, ∃ T ∈ axisFaces, a.val = boxPull g '' (S ×ˢ T) := by
  let B := boxPull g ⁻¹' a.val
  have hc : Convex ℝ B := boxPull_preimage_convex g a.property.2.1
  have he : IsExtreme ℝ RectangleFaces.box B :=
    boxPull_preimage_extreme g (spineFace_extreme_in_square a g hg)
  have hi : boxPull g '' B = a.val := boxPull_image_preimage _ hg
  have hn : B.Nonempty := by
    obtain ⟨x,hx⟩ := a.property.1
    rw [← hi] at hx
    obtain ⟨y,hy,-⟩ := hx
    exact ⟨y,hy⟩
  have h₁ := RectangleFaces.axis_cases (hn.image Prod.fst)
    (show Convex ℝ (Prod.fst '' B) from hc.linear_image (LinearMap.fst ℝ ℝ ℝ))
    (RectangleFaces.fst_extreme he)
  have h₂ := RectangleFaces.axis_cases (hn.image Prod.snd)
    (show Convex ℝ (Prod.snd '' B) from hc.linear_image (LinearMap.snd ℝ ℝ ℝ))
    (RectangleFaces.snd_extreme he)
  refine ⟨_,h₁,_,h₂,?_⟩
  exact hi.symm.trans (congrArg (fun X => boxPull g '' X) (RectangleFaces.eq_prod he hc))

private theorem spineFace_compact (a : SpineFace) : IsCompact a.val := by
  obtain ⟨g,hg⟩ := a.property.2.2
  obtain ⟨S,hS,T,hT,he⟩ := spineFace_chart a g hg.subset
  rw [he]
  exact ((axisFaces_compact hS).prod (axisFaces_compact hT)).image (boxPull_continuous g)

private theorem spineFaces_in_square_finite (g : GaussBasis) :
    {a : SpineFace | a.val ⊆ squareCell g}.Finite := by
  let f (p : Set ℝ × Set ℝ) := boxPull g '' (p.1 ×ˢ p.2)
  apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
  exact ((axisFaces_finite.prod axisFaces_finite).image f).subset (by
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨S,hS,T,hT,he⟩ := spineFace_chart a g ha
    exact ⟨(S,T),⟨hS,hT⟩,he.symm⟩)

private theorem spineFace_val_mem (a : SpineFace) : a.val ⊆ SquareSpine := by
  obtain ⟨g,hg⟩ := a.property.2.2
  rw [squareSpine_eq_iUnion]
  exact hg.subset.trans (Set.subset_iUnion _ g)

private theorem spineFaces_locallyFinite :
    LocallyFinite (fun a : SpineFace => (Subtype.val : SquareSpine → _) ⁻¹' a.val) := by
  intro Q
  have hcont : Continuous squareInclude := continuous_subtype_val.subtype_mk _
  obtain ⟨U,hU,hf⟩ := squareCell_locallyFinite (squareInclude Q)
  refine ⟨squareInclude ⁻¹' U,hcont.continuousAt.preimage_mem_nhds hU,?_⟩
  refine (hf.biUnion fun g _ => spineFaces_in_square_finite g).subset ?_
  intro a ha
  obtain ⟨g,hg⟩ := a.property.2.2
  obtain ⟨Z,hZa,hZU⟩ := ha
  exact Set.mem_iUnion₂.mpr ⟨g,⟨squareInclude Z,hg.subset hZa,hZU⟩,hg.subset⟩

private theorem spineFace_subface (a b : SpineFace) (h : a.val ⊆ b.val) :
    IsExtreme ℝ b.val a.val := by
  obtain ⟨g,hg⟩ := b.property.2.2
  exact (spineFace_extreme_in_square a g (h.trans hg.subset)).mono hg.subset h

private theorem spineFace_no_four (a b c d : SpineFace)
    (hab : a.val ⊂ b.val) (hbc : b.val ⊂ c.val) (hcd : c.val ⊂ d.val) : False := by
  obtain ⟨g,hg⟩ := d.property.2.2
  have hr (x y : SpineFace) (hy : y.val ⊆ squareCell g) (hxy : x.val ⊂ y.val) :
      RectangleFaces.rank (boxPull g ⁻¹' x.val) < RectangleFaces.rank (boxPull g ⁻¹' y.val) := by
    have hx := hxy.le.trans hy
    have he₁ := boxPull_image_preimage g hx
    have he₂ := boxPull_image_preimage g hy
    apply RectangleFaces.rank_strict
    · obtain ⟨w,hw⟩ := x.property.1
      rw [← he₁] at hw
      obtain ⟨p,hp,-⟩ := hw
      exact ⟨p,hp⟩
    · exact boxPull_preimage_convex g x.property.2.1
    · exact boxPull_preimage_extreme g (spineFace_extreme_in_square x g hx)
    · exact boxPull_preimage_convex g y.property.2.1
    · exact boxPull_preimage_extreme g (spineFace_extreme_in_square y g hy)
    · refine (Set.preimage_mono hxy.le).ssubset_of_ne ?_
      intro h
      rw [h] at he₁
      exact hxy.ne (he₁.symm.trans he₂)
  have h₁ := hr a b (hbc.le.trans (hcd.le.trans hg.subset)) hab
  have h₂ := hr b c (hcd.le.trans hg.subset) hbc
  have h₃ := hr c d hg.subset hcd
  have h₄ := RectangleFaces.rank_le (boxPull g ⁻¹' d.val)
  omega


private def squareAsFace (g : GaussBasis) : SpineFace :=
  ⟨squareCell g, ⟨squarePull g 0,0,by simp [gaussUnitSquare],rfl⟩,
    squareCell_convex g, g, IsExtreme.rfl⟩

private def containingFaces (Q : SquareSpine) := {a : SpineFace // Q.val ∈ a.val}

private theorem containingFaces_nonempty (Q : SquareSpine) : Nonempty (containingFaces Q) := by
  have hQ : Q.val ∈ ⋃ g, squareCell g := squareSpine_eq_iUnion ▸ Q.property
  obtain ⟨g,hg⟩ := Set.mem_iUnion.mp hQ
  exact ⟨⟨squareAsFace g,hg⟩⟩

private def faceAt (Q : SquareSpine) : SpineFace := by
  let C := ⋂ a : containingFaces Q, a.val.val
  have hQ : Q.val ∈ C := Set.mem_iInter.mpr fun a => a.property
  refine ⟨C,⟨Q.val,hQ⟩,convex_iInter fun a => a.val.property.2.1,?_⟩
  have hB := (containingFaces_nonempty Q).some
  obtain ⟨g,hg⟩ := hB.val.property.2.2
  refine ⟨g,hg.trans ?_⟩
  refine ⟨Set.iInter_subset _ hB,?_⟩
  intro x hx y hy z hz hxyz
  apply Set.mem_iInter.mpr
  intro a
  have hza := Set.mem_iInter.mp hz a
  have hzb := Set.mem_iInter.mp hz hB
  obtain ⟨c,hc,he,_⟩ := spineFace_inter hB.val a.val ⟨z,hzb,hza⟩
  have hz' : z ∈ c.val := hc.symm ▸ (show z ∈ hB.val.val ∩ a.val.val from ⟨hzb,hza⟩)
  have hx' : x ∈ hB.val.val ∩ a.val.val := hc ▸ he.left_mem_of_mem_openSegment hx hy hz' hxyz
  exact hx'.2

private theorem mem_faceAt (Q : SquareSpine) : Q.val ∈ (faceAt Q).val :=
  Set.mem_iInter.mpr fun a : containingFaces Q => a.property

private theorem faceAt_le (Q : SquareSpine) (a : SpineFace) (h : Q.val ∈ a.val) :
    (faceAt Q).val ⊆ a.val :=
  Set.iInter_subset _ (⟨a,h⟩ : containingFaces Q)

private theorem faceAt_monotone_near (Q : SquareSpine) :
    ∀ᶠ R : SquareSpine in 𝓝 Q, (faceAt Q).val ⊆ (faceAt R).val := by
  obtain ⟨U,hU,hf⟩ := spineFaces_locallyFinite Q
  let B := {a : SpineFace | ((Subtype.val : SquareSpine → _) ⁻¹' a.val ∩ U).Nonempty}
  have he : ∀ᶠ R : SquareSpine in 𝓝 Q, ∀ a ∈ B, Q.val ∉ a.val → R.val ∉ a.val :=
    (hf.eventually_all).2 (fun a ha => by
      by_cases h : Q.val ∈ a.val
      · exact Filter.Eventually.of_forall fun _ hn => (hn h).elim
      · have hc : IsClosed ((Subtype.val : SquareSpine → _) ⁻¹' a.val) :=
          (spineFace_compact a).isClosed.preimage continuous_subtype_val
        have hnh : ∀ᶠ R : SquareSpine in 𝓝 Q, R.val ∉ a.val := hc.isOpen_compl.mem_nhds h
        exact hnh.mono fun _ hm _ => hm)
  filter_upwards [hU,he] with R hRU hR
  intro x hx
  apply Set.mem_iInter.mpr
  intro a
  have ha : a.val ∈ B := ⟨R,a.property,hRU⟩
  have hQa : Q.val ∈ a.val.val := by
    by_contra hn
    exact hR a.val ha hn a.property
  exact faceAt_le Q a.val hQa hx

private theorem axisFaces_reflection {X : Set ℝ} (hX : X ∈ axisFaces) :
    ∃ r ∈ X, ∀ x ∈ X, 2*r-x ∈ X := by
  simp only [axisFaces,Set.mem_insert_iff,Set.mem_singleton_iff] at hX
  rcases hX with rfl | rfl | rfl
  · refine ⟨0,⟨by norm_num,by norm_num⟩,?_⟩
    intro x hx
    obtain ⟨h₁,h₂⟩ := hx
    exact ⟨by linarith,by linarith⟩
  all_goals
    refine ⟨_,rfl,?_⟩
    intro x hx
    rw [Set.mem_singleton_iff] at hx ⊢
    rw [hx]
    ring

private theorem spineFace_has_center (a : SpineFace) :
    ∃ P ∈ a.val, ∀ Q ∈ a.val, ∃ R ∈ a.val, (1/2 : ℝ) • Q + (1/2 : ℝ) • R = P := by
  obtain ⟨g,hg⟩ := a.property.2.2
  obtain ⟨S,hS,T,hT,he⟩ := spineFace_chart a g hg.subset
  obtain ⟨s,hs,hs'⟩ := axisFaces_reflection hS
  obtain ⟨t,ht,ht'⟩ := axisFaces_reflection hT
  rw [he]
  refine ⟨boxPull g (s,t),⟨(s,t),⟨hs,ht⟩,rfl⟩,?_⟩
  rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
  refine ⟨boxPull g (2*s-x,2*t-y),⟨_,⟨hs' x hx,ht' y hy⟩,rfl⟩,?_⟩
  rw [← boxPull_mix _ _ _ _ _ (by norm_num)]
  congr 1
  ext <;> change (1/2 : ℝ) * _ + (1/2 : ℝ) * _ = _ <;> ring

private def facePoint (a : SpineFace) : SquareSpine :=
  ⟨(spineFace_has_center a).choose,spineFace_val_mem a (spineFace_has_center a).choose_spec.1⟩

private theorem facePoint_mem (a : SpineFace) : (facePoint a).val ∈ a.val :=
  (spineFace_has_center a).choose_spec.1

private theorem faceAt_facePoint (a : SpineFace) : faceAt (facePoint a) = a := by
  have he := faceAt_le (facePoint a) a (facePoint_mem a)
  apply Subtype.ext
  refine Set.Subset.antisymm he ?_
  intro x hx
  obtain ⟨y,hy,hxy⟩ := (spineFace_has_center a).choose_spec.2 x hx
  exact (spineFace_subface _ _ he).left_mem_of_mem_openSegment hx hy
    (mem_faceAt (facePoint a)) ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,hxy⟩

private abbrev HermitianCoord := ℝ × ℂ × ℝ

private def hermitianEval (p : HermitianCoord) (a b : ℂ) : ℝ :=
  p.1 * Complex.normSq a + p.2.2 * Complex.normSq b + 2 * (p.2.1 * b * star a).re

private def hermitianForm (p : HermitianCoord) (v : GaussPair) :=
  hermitianEval p (GaussianInt.toComplex v.1) (GaussianInt.toComplex v.2)

private def positiveForms : Set HermitianCoord :=
  {p | ∀ a b : ℂ, a ≠ 0 ∨ b ≠ 0 → 0 < hermitianEval p a b}

private theorem hermitianEval_mix (p q : HermitianCoord) (r s : ℝ) (a b : ℂ) :
    hermitianEval (r • p + s • q) a b = r * hermitianEval p a b + s * hermitianEval q a b := by
  simp only [hermitianEval,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
    smul_eq_mul,Complex.smul_re,Complex.smul_im,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im]
  ring

private theorem positiveForms_convex : Convex ℝ positiveForms := by
  intro p hp q hq r s hr hs hrs a b hab
  rw [hermitianEval_mix]
  rcases hr.eq_or_lt with he | he
  · subst r
    simp only [zero_add] at hrs
    simpa [hrs] using hq a b hab
  · exact add_pos_of_pos_of_nonneg (mul_pos he (hp a b hab)) (mul_nonneg hs (hq a b hab).le)

private def hermitianFromChart (r : ℝ) (p : ℂ × ℝ) : HermitianCoord :=
  (r, r • p.1, r * (Complex.normSq p.1 + p.2))

private theorem hermitianEval_fromChart (r : ℝ) (p : ℂ × ℝ) (a b : ℂ) :
    hermitianEval (hermitianFromChart r p) a b =
      r * (Complex.normSq (a + p.1*b) + p.2 * Complex.normSq b) := by
  simp only [hermitianEval,hermitianFromChart,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

private theorem hermitianForm_fromChart (r : ℝ) (p : ℂ × ℝ) (v : GaussPair) :
    hermitianForm (hermitianFromChart r p) v = r * chartValue p v :=
  hermitianEval_fromChart _ _ _ _

private theorem hermitianFromChart_positive {r : ℝ} (hr : 0 < r) (p : PositiveChart) :
    hermitianFromChart r p.val ∈ positiveForms := by
  intro a b hab
  rw [hermitianEval_fromChart]
  apply mul_pos hr
  by_cases hb : b = 0
  · simpa [hb] using Complex.normSq_pos.mpr (hab.resolve_right (fun h => h hb))
  · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (mul_pos p.property
      (Complex.normSq_pos.mpr hb))

private theorem hermitian_positive_first (p : positiveForms) : 0 < p.val.1 := by
  have h := p.property 1 0 (Or.inl one_ne_zero)
  simpa [hermitianEval] using h

private def hermitianChartVal (p : HermitianCoord) : ℂ × ℝ :=
  ((p.1⁻¹ : ℝ) • p.2.1, p.2.2 / p.1 - Complex.normSq ((p.1⁻¹ : ℝ) • p.2.1))

private theorem hermitianFromChart_inverse (p : HermitianCoord) (hp : p.1 ≠ 0) :
    hermitianFromChart p.1 (hermitianChartVal p) = p := by
  refine Prod.ext (by rfl) ?_
  apply Prod.ext
  · change p.1 • (p.1⁻¹ • p.2.1) = p.2.1
    rw [smul_smul,mul_inv_cancel₀ hp,one_smul]
  · change p.1 * (_ + (p.2.2 / p.1 - _)) = p.2.2
    have he : Complex.normSq (p.1⁻¹ • p.2.1) +
        (p.2.2 / p.1 - Complex.normSq (p.1⁻¹ • p.2.1)) = p.2.2/p.1 := by ring
    simp only [hermitianChartVal] 
    rw [he,← mul_div_assoc,mul_div_cancel_left₀ _ hp]

private def hermitianChart (p : positiveForms) : PositiveChart :=
  ⟨hermitianChartVal p.val, by
    have hr := hermitian_positive_first p
    have he := p.property (-(hermitianChartVal p.val).1) 1 (Or.inr one_ne_zero)
    conv at he => rhs; arg 1; rw [← hermitianFromChart_inverse p.val hr.ne']
    rw [hermitianEval_fromChart] at he
    simp only [mul_one,neg_add_cancel,Complex.normSq_zero,Complex.normSq_one,zero_add] at he
    exact pos_of_mul_pos_right he hr.le⟩

private theorem hermitianChart_continuous : Continuous hermitianChart := by
  have hp : Continuous (fun p : positiveForms => p.val.1) := continuous_fst.comp continuous_subtype_val
  have hz : Continuous (fun p : positiveForms => (hermitianChartVal p.val).1) :=
    (hp.inv₀ fun p => (hermitian_positive_first p).ne').smul
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
  have ht : Continuous (fun p : positiveForms => (hermitianChartVal p.val).2) :=
    ((continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).div hp
      (fun p => (hermitian_positive_first p).ne')).sub (Complex.continuous_normSq.comp hz)
  exact (hz.prodMk ht).subtype_mk _

private def hermitianRetract (p : positiveForms) : SquareSpine :=
  ⟨chartDef (hermitianChart p,1),chartDef_one_mem _⟩

private theorem hermitianRetract_continuous : Continuous hermitianRetract :=
  (chartDef_continuous.comp (hermitianChart_continuous.prodMk continuous_const)).subtype_mk _

private def hermitianInclude (Q : SquareSpine) : positiveForms :=
  let p := formChart (squareInclude Q)
  ⟨hermitianFromChart (chartMinimum p.val)⁻¹ p.val,
    hermitianFromChart_positive (inv_pos.mpr (chartMinimum_pos p)) p⟩

private theorem hermitianInclude_eval (Q : SquareSpine) (v : GaussPair) :
    hermitianForm (hermitianInclude Q).val v = Q.val v := by
  unfold hermitianInclude
  rw [hermitianForm_fromChart,← div_eq_inv_mul]
  exact congrFun (formChart_inverse (squareInclude Q)) v

private theorem hermitianForm_injective : Function.Injective hermitianForm := by
  intro p q h
  have h₀ := congrFun h (1,0)
  have h₁ := congrFun h (0,1)
  have h₂ := congrFun h (1,1)
  have hi : GaussianInt.toComplex (⟨0,1⟩ : GaussianInt) = Complex.I := by
    norm_num [GaussianInt.toComplex_def']
  have h₃ := congrFun h (⟨0,1⟩,1)
  simp [hermitianForm,hermitianEval,hi,Complex.mul_re,Complex.mul_im,Complex.star_def] at h₀ h₁ h₂ h₃
  apply Prod.ext h₀
  apply Prod.ext _ h₁
  apply Complex.ext <;> linarith

private theorem hermitianRetract_fixes (Q : SquareSpine) : hermitianRetract (hermitianInclude Q) = Q := by
  have h (p : PositiveChart) (r : ℝ) (hr : 0 < r) :
      hermitianChart ⟨hermitianFromChart r p.val,hermitianFromChart_positive hr p⟩ = p := by
    apply Subtype.ext
    apply Prod.ext
    · change r⁻¹ • (r • p.val.1) = _
      rw [smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
    · change r * (Complex.normSq p.val.1 + p.val.2) / r -
        Complex.normSq (r⁻¹ • (r • p.val.1)) = _
      rw [smul_smul,inv_mul_cancel₀ hr.ne',one_smul,mul_div_cancel_left₀ _ hr.ne']
      ring
  apply Subtype.ext
  change chartDef (hermitianChart (hermitianInclude Q),1) = Q.val
  rw [show (hermitianChart (hermitianInclude Q)) = formChart (squareInclude Q) from
    h _ _ (inv_pos.mpr (chartMinimum_pos _))]
  exact congrArg Subtype.val (squareRetract_fixes Q)


private theorem faceAt_on_openSegment (a b : SquareSpine)
    (h : (faceAt a).val ⊆ (faceAt b).val) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (hrs : r+s=1) :
    ∃ c : SquareSpine, c.val = r • a.val + s • b.val ∧ faceAt c = faceAt b := by
  have ha := h (mem_faceAt a)
  have hb := mem_faceAt b
  have hc := (faceAt b).property.2.1 ha hb hr.le hs.le hrs
  let c : SquareSpine := ⟨_,spineFace_val_mem _ hc⟩
  have he := faceAt_le c (faceAt b) hc
  refine ⟨c,rfl,Subtype.ext (he.antisymm ?_)⟩
  apply faceAt_le b
  exact (spineFace_subface _ _ he).right_mem_of_mem_openSegment ha hb (mem_faceAt c)
    ⟨r,s,hr,hs,hrs,rfl⟩

private def carrierFaces (l : List SpineFace) : Set GaussForm :=
  {Q | ∃ p : SquareSpine, p.val = Q ∧ faceAt p ∈ l}

private theorem face_rel_of_mem {l : List SpineFace}
    (hl : l.Pairwise (fun a b => a.val ⊆ b.val)) {a b : SpineFace}
    (ha : a ∈ l) (hb : b ∈ l) : a.val ⊆ b.val ∨ b.val ⊆ a.val := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.mp ha with hac | hat
    · rw [hac]
      rcases List.mem_cons.mp hb with hbc | hbt
      · rw [hbc]
        exact Or.inl Subset.rfl
      · exact Or.inl (hl.1 _ hbt)
    · rcases List.mem_cons.mp hb with hbc | hbt
      · rw [hbc]
        exact Or.inr (hl.1 _ hat)
      · exact ih hl.2 hat hbt

private theorem carrierFaces_convex (l : List SpineFace)
    (hl : l.Pairwise (fun a b => a.val ⊆ b.val)) :
    Convex ℝ (carrierFaces l) := by
  rintro _ ⟨a,rfl,ha⟩ _ ⟨b,rfl,hb⟩ r s hr hs hrs
  by_cases hr' : r = 0
  · have hs' : s = 1 := by linarith
    simp [hr',hs']
    exact ⟨b,rfl,hb⟩
  by_cases hs' : s = 0
  · have hr'' : r = 1 := by linarith
    simp [hr'',hs']
    exact ⟨a,rfl,ha⟩
  have hr₀ := lt_of_le_of_ne hr (Ne.symm hr')
  have hs₀ := lt_of_le_of_ne hs (Ne.symm hs')
  have hxy : (faceAt a).val ⊆ (faceAt b).val ∨ (faceAt b).val ⊆ (faceAt a).val := by
    exact face_rel_of_mem hl ha hb
  rcases hxy with he | he
  · obtain ⟨c,hc,hface⟩ := faceAt_on_openSegment a b he r s hr₀ hs₀ hrs
    exact ⟨c,hc,hface.symm ▸ hb⟩
  · obtain ⟨c,hc,hface⟩ := faceAt_on_openSegment b a he s r hs₀ hr₀ (add_comm r s ▸ hrs)
    exact ⟨c,hc.trans (add_comm _ _),hface.symm ▸ ha⟩


private theorem hermitianHull_retract (l : List SpineFace)
    (hl : l.Pairwise (fun a b => a.val ⊆ b.val)) {p : positiveForms}
    (hp : p.val ∈ convexHull ℝ {x | ∃ a ∈ l, (hermitianInclude (facePoint a)).val = x}) :
    faceAt (hermitianRetract p) ∈ l := by
  have hc : Convex ℝ (hermitianForm ⁻¹' carrierFaces l) := by
    intro x hx y hy r s hr hs hrs
    have he : hermitianForm (r • x+s • y) = r • hermitianForm x+s • hermitianForm y := by
      funext v
      exact hermitianEval_mix _ _ _ _ _ _
    change hermitianForm (r • x + s • y) ∈ carrierFaces l
    rw [he]
    exact carrierFaces_convex l hl hx hy hr hs hrs
  have hsub : {x | ∃ a ∈ l, (hermitianInclude (facePoint a)).val = x} ⊆
      hermitianForm ⁻¹' carrierFaces l := by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨facePoint a,(funext (hermitianInclude_eval (facePoint a))).symm,by
      simpa only [faceAt_facePoint] using ha⟩
  obtain ⟨q,hq,hf⟩ := convexHull_min hsub hc hp
  have he : hermitianInclude q = p := by
    apply Subtype.ext
    apply hermitianForm_injective
    exact (funext (hermitianInclude_eval q)).trans hq
  rw [← he,hermitianRetract_fixes]
  exact hf


private def compatibleFaces (l : List SpineFace) : Prop :=
  ∃ Q : GaussForm, ∀ a ∈ l, Q ∈ a.val

private theorem compatibleFaces_sublist {l k : List SpineFace}
    (hl : compatibleFaces l) (hk : k.Sublist l) : compatibleFaces k :=
  ⟨hl.choose,fun a ha => hl.choose_spec a (hk.subset ha)⟩

private def faceIntersection (l : List SpineFace) : Set GaussForm :=
  {Q | ∀ a ∈ l, Q ∈ a.val}

private theorem compatibleFaces_exists (l : List SpineFace) (hl : l ≠ [])
    (hc : compatibleFaces l) : ∃ a : SpineFace, a.val = faceIntersection l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases hl' : l = []
    · subst l
      exact ⟨a, by ext Q; simp [faceIntersection]⟩
    · have ht : compatibleFaces l := compatibleFaces_sublist hc (List.sublist_cons_self ..)
      obtain ⟨b,hb⟩ := ih hl' ht
      have hm (Q : GaussForm) : Q ∈ a.val ∩ b.val ↔ Q ∈ faceIntersection (a :: l) := by
        simp [hb,faceIntersection,List.forall_mem_cons]
      obtain ⟨Q,hQ⟩ := hc
      obtain ⟨c,he,-,-⟩ := spineFace_inter a b ⟨Q,(hm Q).mpr hQ⟩
      exact ⟨c,he.trans (Set.ext hm)⟩

private def faceMeet (l : List SpineFace) : SpineFace := by
  classical
  exact if h : ∃ a : SpineFace, a.val = faceIntersection l then h.choose else squareAsFace 1

private theorem faceMeet_val {l : List SpineFace} (hl : l ≠ []) (hc : compatibleFaces l) :
    (faceMeet l).val = faceIntersection l := by
  have h := compatibleFaces_exists l hl hc
  unfold faceMeet
  rw [dif_pos h]
  exact h.choose_spec

private theorem faceMeet_le {l k : List SpineFace} (hl : l ≠ []) (hk : k ≠ [])
    (hc : compatibleFaces l) (h : k.Sublist l) :
    (faceMeet l).val ⊆ (faceMeet k).val := by
  rw [faceMeet_val hl hc,faceMeet_val hk (compatibleFaces_sublist hc h)]
  exact fun Q hQ a ha => hQ a (h.subset ha)


private theorem subdivMeet_weak {R : Type*} [CommRing R] {l m : List SpineFace}
    (hl : compatibleFaces l)
    (hm : m ∈ (GeometricLists.subdivSimplex faceMeet l : GeometricLists.Chains R SpineFace).support) :
    m.Pairwise (fun a b => a.val ⊆ b.val) := by
  generalize hn : l.length = n
  induction n using Nat.strongRecOn generalizing l m with
  | ind n ih =>
    by_cases hnil : l = []
    · subst l
      have h := GeometricLists.mem_support_subdivSimplex faceMeet hm
      have he : m = [] := List.length_eq_zero_iff.mp h
      simp [he]
    · obtain ⟨i,t,ht,rfl⟩ := GeometricLists.mem_support_subdiv_step faceMeet hnil hm
      have hsub : (l.eraseIdx ↑i).Sublist l := List.eraseIdx_sublist _ _
      have he := List.length_eraseIdx_add_one i.isLt
      have hi : (l.eraseIdx ↑i).length < n := by omega
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih _ hi (compatibleFaces_sublist hl hsub) ht rfl⟩
      intro a ha
      obtain ⟨k,hk,hk',rfl⟩ := GeometricLists.mem_subdivSimplex_center faceMeet ht ha
      exact faceMeet_le hnil hk hl (hk'.trans hsub)

private theorem faces_retract_small_simplices
    {K : Set positiveForms} (hK : IsCompact K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ K, ∀ l : List positiveForms,
      (∀ x ∈ l, dist x q < ε) →
      compatibleFaces (l.map (faceAt ∘ hermitianRetract)) := by
  let U (q : positiveForms) :=
    {x : positiveForms | (faceAt (hermitianRetract q)).val ⊆ (faceAt (hermitianRetract x)).val}
  have hU (q : positiveForms) : U q ∈ 𝓝 q :=
    (hermitianRetract_continuous.continuousAt.tendsto.eventually
      (faceAt_monotone_near (hermitianRetract q)))
  have hcover : K ⊆ ⋃ q, interior (U q) := fun q hq =>
    Set.mem_iUnion.mpr ⟨q,mem_interior_iff_mem_nhds.mpr (hU q)⟩
  obtain ⟨ε,hε,he⟩ := lebesgue_number_lemma_of_metric hK (fun _ => isOpen_interior) hcover
  refine ⟨ε,hε,fun q hq l hl => ?_⟩
  obtain ⟨v,hv⟩ := he q hq
  refine ⟨(hermitianRetract v).val,?_⟩
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  exact (interior_subset (hv (hl x hx))) (mem_faceAt (hermitianRetract v))

open GeometricLists

instance : PartialOrder SpineFace := PartialOrder.lift Subtype.val Subtype.val_injective

theorem faceMeet_mem_flag {k l : List SpineFace} (hl : l.Pairwise (· ≤ ·))
    (hk : k ≠ []) (hsub : k ⊆ l) : faceMeet k ∈ l := by
  have hmin : ∃ a ∈ k, ∀ b ∈ k, a ≤ b := by
    induction k with
    | nil => contradiction
    | cons b t ih =>
      by_cases ht : t = []
      · subst t
        exact ⟨b,by simp,by simp⟩
      · obtain ⟨a,ha,ham⟩ := ih ht (fun x hx => hsub (by simp [hx]))
        rcases face_rel_of_mem hl (hsub (by simp : b ∈ b :: t))
          (hsub (by simp [ha] : a ∈ b :: t)) with h | h
        · exact ⟨b,by simp,fun x hx => (List.mem_cons.mp hx).elim
            (fun e => e ▸ le_rfl) (fun hxt => le_trans h (ham x hxt))⟩
        · exact ⟨a,by simp [ha],fun x hx => (List.mem_cons.mp hx).elim
            (fun e => e.symm ▸ h) (ham x)⟩
  obtain ⟨a,ha,ham⟩ := hmin
  have hc : compatibleFaces k := by
    obtain ⟨x,hx⟩ := a.property.1
    exact ⟨x,fun b hb => ham b hb hx⟩
  have he : faceMeet k = a := by
    apply Subtype.ext
    rw [faceMeet_val hk hc]
    exact Set.Subset.antisymm (fun x hx => hx a ha) (fun x hx b hb => ham b hb hx)
  exact he.symm ▸ hsub ha

def faceCoordinate (a : SpineFace) : HermitianCoord :=
  (hermitianInclude (facePoint a)).val

def roundFace (x : HermitianCoord) : SpineFace := by
  classical
  exact if h : x ∈ positiveForms then faceAt (hermitianRetract ⟨x,h⟩) else squareAsFace 1

theorem roundFace_pos (x : positiveForms) :
    roundFace x.val = faceAt (hermitianRetract x) := by
  simp [roundFace,x.property]

variable {R : Type*} [CommRing R]

def rounded : Chains R HermitianCoord →ₗ[R] Chains R SpineFace :=
  strictProj.comp ((subdiv faceMeet).comp (relabel roundFace))

theorem rounded_boundary (c : Chains R HermitianCoord)
    (hc : ∀ l ∈ c.support, compatibleFaces (l.map roundFace)) :
    boundary (rounded c) = rounded (boundary c) := by
  change boundary (strictProj (subdiv faceMeet (relabel roundFace c))) =
    strictProj (subdiv faceMeet (relabel roundFace (boundary c)))
  rw [boundary_strictProj, boundary_subdiv, relabel_boundary]
  intro m hm
  obtain ⟨k,hk,hm⟩ := mem_support_lin (subdivSimplex faceMeet) hm
  obtain ⟨l,hl,rfl⟩ := mem_support_relabel _ hk
  exact subdivMeet_weak (hc l hl) hm

theorem rounded_support {c : Chains R HermitianCoord} {m : List SpineFace}
    (hm : m ∈ (rounded c).support) :
    m.Pairwise (· < ·) ∧ ∃ l ∈ c.support, m.length = l.length ∧
      ∀ a ∈ m, ∃ k : List SpineFace, k ≠ [] ∧ k.Sublist (l.map roundFace) ∧ a = faceMeet k := by
  obtain ⟨hm,hs⟩ := mem_support_strictProj hm
  obtain ⟨k,hk,hm⟩ := mem_support_lin (subdivSimplex faceMeet) hm
  obtain ⟨l,hl,rfl⟩ := mem_support_relabel _ hk
  exact ⟨hs,l,hl,(mem_support_subdivSimplex faceMeet hm).trans (List.length_map _),
    fun _ ha => mem_subdivSimplex_center faceMeet hm ha⟩

def roundFlag (j : ℕ) : Chains R SpineFace →ₗ[R] Chains R SpineFace :=
  rounded.comp ((roundsLinear j).comp (relabel faceCoordinate))

theorem roundFlag_round_support (j : ℕ) {l : List SpineFace} (hl : l.Pairwise (· ≤ ·))
    {m : List HermitianCoord}
    (hm : m ∈ (roundsLinear j (relabel faceCoordinate (Finsupp.single l (1 : R)))).support) :
    m.length = l.length ∧ (m.map roundFace) ⊆ l := by
  rw [relabel_single] at hm
  obtain ⟨k,hk,hlen,hh⟩ := roundsLinear_support j _ hm
  have he := Finset.mem_singleton.mp (Finsupp.support_single_subset hk)
  subst k
  refine ⟨hlen.trans (List.length_map _),?_⟩
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  have hsub : {x | x ∈ l.map faceCoordinate} ⊆ positiveForms := by
    intro y hy
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    exact (hermitianInclude (facePoint b)).property
  have hhx := hh (subset_convexHull ℝ _ hx)
  have hpos : x ∈ positiveForms := convexHull_min hsub positiveForms_convex hhx
  rw [roundFace_pos (⟨x,hpos⟩ : positiveForms)]
  exact hermitianHull_retract l hl (convexHull_mono
    (fun y hy => List.mem_map.mp hy) hhx)

theorem roundFlag_supported (j : ℕ) {l m : List SpineFace} (hl : l.Pairwise (· < ·))
    (hm : m ∈ (roundFlag j (Finsupp.single l (1 : R))).support) : m = l := by
  obtain ⟨hs,k,hk,hlen,hcenters⟩ := rounded_support hm
  have hw : l.Pairwise (· ≤ ·) := hl.imp (fun h => h.le)
  obtain ⟨hklen,hsub⟩ := roundFlag_round_support j hw hk
  have hml : m ⊆ l := by
    intro a ha
    obtain ⟨t,ht,htk,rfl⟩ := hcenters a ha
    exact faceMeet_mem_flag hw ht (fun b hb => hsub (htk.subset hb))
  have hsl := List.sublist_of_subperm_of_pairwise (List.subperm_of_subset hs.nodup hml) hs hl
  exact hsl.eq_of_length (hlen.trans hklen)

theorem roundFlag_boundary_single (j : ℕ) {l : List SpineFace} (hl : l.Pairwise (· ≤ ·)) :
    boundary (roundFlag j (Finsupp.single l (1 : R))) =
      roundFlag j (boundary (Finsupp.single l 1)) := by
  change boundary (rounded (roundsLinear j (relabel faceCoordinate (Finsupp.single l 1)))) =
    rounded (roundsLinear j (relabel faceCoordinate (boundary (Finsupp.single l 1))))
  rw [rounded_boundary,roundsLinear_apply,boundary_subdivRounds,relabel_boundary,
    ← roundsLinear_apply]
  intro m hm
  obtain ⟨_,hsub⟩ := roundFlag_round_support j hl hm
  cases l with
  | nil =>
    have he : m.map roundFace = [] := by simpa using hsub
    rw [he]
    exact ⟨0,by simp⟩
  | cons a l =>
    obtain ⟨x,hx⟩ := a.property.1
    refine ⟨x,fun b hb => ?_⟩
    obtain rfl | hb := List.mem_cons.mp (hsub hb)
    · exact hx
    · exact (List.pairwise_cons.mp hl).1 b hb hx

-- The carrier condition forces the image to be supported on the original flag.
-- Its first face has coefficient one, which determines the remaining coefficient.
theorem roundFlag_single (j : ℕ) {l : List SpineFace} (hl : l.Pairwise (· < ·)) :
    roundFlag j (Finsupp.single l (1 : R)) = Finsupp.single l 1 := by
  classical
  have hn (j : ℕ) : roundsLinear j (Finsupp.single [] (1 : R) : Chains R HermitianCoord) =
      Finsupp.single [] 1 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change subdiv mean (roundsLinear j (Finsupp.single [] 1)) = _
      rw [ih,subdiv_single,one_smul,subdivSimplex,dif_pos rfl]
  generalize he : l.length = n
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    cases l with
    | nil =>
      change rounded (roundsLinear j (relabel faceCoordinate (Finsupp.single [] 1))) = _
      rw [relabel_single,List.map_nil,hn]
      simp [rounded,subdiv_single,subdivSimplex,strictProj_single]
    | cons a l =>
      let c : Chains R SpineFace := roundFlag j (Finsupp.single (a :: l) 1)
      have hc : c = Finsupp.single (a :: l) (c (a :: l)) := by
        ext k
        by_cases hk : k = a :: l
        · simp [hk]
        · rw [Finsupp.single_eq_of_ne hk]
          exact Finsupp.notMem_support_iff.mp
            (fun hm => hk (roundFlag_supported j hl hm))
      have hb : boundary c = boundary (Finsupp.single (a :: l) 1) := by
        rw [show c = roundFlag j (Finsupp.single (a :: l) 1) from rfl,
          roundFlag_boundary_single j (hl.imp (fun h => h.le))]
        apply linear_agree (roundFlag j) LinearMap.id _
        intro m hm
        obtain ⟨k,hk,i,rfl⟩ := mem_support_boundary hm
        have hk' := Finset.mem_singleton.mp (Finsupp.support_single_subset hk)
        subst k
        exact ih _ (by have := List.length_eraseIdx_add_one i.isLt; omega)
          (hl.sublist (List.eraseIdx_sublist _ _)) rfl
      have ha : a ∉ l := fun ha => lt_irrefl a ((List.pairwise_cons.mp hl).1 _ ha)
      have hcoeff := congrArg (fun v : Chains R SpineFace => v l) hb
      rw [hc,boundary_single,boundary_single,one_smul,Finsupp.smul_apply,
        boundarySimplex_tail _ _ ha,smul_eq_mul,mul_one] at hcoeff
      exact hc.trans (congrArg (Finsupp.single (a :: l)) hcoeff)

variable {R : Type*} [CommRing R]

def IsFlagChain (n : ℕ) (c : Chains R SpineFace) : Prop :=
  ∀ l ∈ c.support, l.length = n ∧ l.Pairwise (· < ·)

theorem boundary_isFlagChain {n : ℕ} {c : Chains R SpineFace}
    (hc : IsFlagChain (n+1) c) : IsFlagChain n (boundary c) := by
  intro m hm
  obtain ⟨l,hl,i,rfl⟩ := mem_support_boundary hm
  obtain ⟨hn,hs⟩ := hc l hl
  have hi := List.length_eraseIdx_add_one i.isLt
  exact ⟨by omega,hs.sublist (List.eraseIdx_sublist _ _)⟩

-- Subdivide a cone in the convex space of positive forms until each rounded
-- simplex lies in the domain of the face-intersection subdivision.
theorem flagChain_fill {n : ℕ} {c : Chains R SpineFace}
    (hc : IsFlagChain n c) (hz : boundary c = 0) :
    ∃ d : Chains R SpineFace, IsFlagChain (n+1) d ∧ boundary d = c := by
  classical
  let a := faceCoordinate (squareAsFace 1)
  let b := cone a (relabel faceCoordinate c)
  have hb : boundary b = relabel faceCoordinate c := by
    rw [boundary_cone, ← relabel_boundary, hz, map_zero, map_zero, sub_zero]
  have hverts (l : List HermitianCoord) (hl : l ∈ b.support) :
      l.length = n+1 ∧ ∀ x ∈ l, x ∈ positiveForms := by
    obtain ⟨m,hm,rfl⟩ := mem_support_cone _ hl
    obtain ⟨k,hk,rfl⟩ := mem_support_relabel _ hm
    refine ⟨by simp [(hc k hk).1, Nat.add_comm],?_⟩
    intro x hx
    obtain rfl | hx := List.mem_cons.mp hx
    · exact (hermitianInclude (facePoint (squareAsFace 1))).property
    · obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
      exact (hermitianInclude (facePoint t)).property
  let T : Finset HermitianCoord := b.support.biUnion List.toFinset
  let S := convexHull ℝ (↑T : Set HermitianCoord)
  have hS : IsCompact S := T.finite_toSet.isCompact_convexHull ℝ
  have hpos : S ⊆ positiveForms := by
    apply convexHull_min _ positiveForms_convex
    intro x hx
    obtain ⟨l,hl,hx⟩ := Finset.mem_biUnion.mp hx
    exact (hverts l hl).2 x (List.mem_toFinset.mp hx)
  have hls (l : List HermitianCoord) (hl : l ∈ b.support) : listHull l ⊆ S :=
    convexHull_mono (fun x hx => Finset.mem_biUnion.mpr ⟨l,hl,List.mem_toFinset.mpr hx⟩)
  let K := (Subtype.val : positiveForms → HermitianCoord) ⁻¹' S
  have hK : IsCompact K := Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
    hS (fun x hx => ⟨⟨x,hpos hx⟩,rfl⟩)
  obtain ⟨ε,hε,hsmall⟩ := faces_retract_small_simplices hK
  let D := Metric.diam S
  let r : ℝ := 1-((n+1 : ℕ) : ℝ)⁻¹
  have hn : 0 < n+1 := Nat.succ_pos _
  have hr : 0 ≤ r := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hn))
  have hr' : r < 1 := sub_lt_self _ (inv_pos.mpr (by exact_mod_cast hn))
  have ht : Tendsto (fun j : ℕ => r^j * D) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').mul_const D
  obtain ⟨j,hj⟩ := ((tendsto_order.mp ht).2 ε hε).exists
  have hctrl := subdivRounds_control j b S (n+1) hn D Metric.diam_nonneg
    (fun l hl => ⟨(hverts l hl).1.le,hls l hl,fun x hx y hy =>
      Metric.dist_le_diam_of_mem hS.isBounded (hls l hl (subset_convexHull ℝ _ hx))
        (hls l hl (subset_convexHull ℝ _ hy))⟩)
  let b' := subdivRounds j b
  have hcompat (l : List HermitianCoord) (hl : l ∈ b'.support) :
      compatibleFaces (l.map roundFace) := by
    obtain ⟨_,hull,hdiam⟩ := hctrl l hl
    have hp (x : HermitianCoord) (hx : x ∈ l) : x ∈ positiveForms :=
      hpos (hull (subset_convexHull ℝ _ hx))
    cases l with
    | nil => exact ⟨0,by simp⟩
    | cons x xs =>
      let q : positiveForms := ⟨x,hp x List.mem_cons_self⟩
      let lp : List positiveForms := (x :: xs).attach.map (fun y => ⟨y.val,hp y.val y.property⟩)
      have hq : q ∈ K := hull (subset_convexHull ℝ _ List.mem_cons_self)
      have he : lp.map (faceAt ∘ hermitianRetract) = (x :: xs).map roundFace := by
        simp only [lp,List.map_map]
        rw [← List.attach_map_val (l := x :: xs)]
        apply List.map_congr_left
        intro y _
        exact (roundFace_pos ⟨y.val,hp _ y.property⟩).symm
      rw [← he]
      apply hsmall q hq lp
      intro y hy
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
      exact (hdiam _ z.property _ List.mem_cons_self).trans_lt hj
  refine ⟨rounded b',?_,?_⟩
  · intro l hl
    obtain ⟨hs,m,hm,hlen,_⟩ := rounded_support hl
    rw [show b' = roundsLinear j b from (roundsLinear_apply j b).symm] at hm
    obtain ⟨k,hk,hlen',_⟩ := roundsLinear_support j b hm
    exact ⟨hlen.trans (hlen'.trans (hverts k hk).1),hs⟩
  · rw [rounded_boundary b' hcompat,show boundary b' = subdivRounds j (boundary b)
      from boundary_subdivRounds j b,hb,← roundsLinear_apply]
    apply linear_agree (roundFlag j) LinearMap.id c
    intro l hl
    exact roundFlag_single j (hc l hl).2

theorem flagChain_four_zero {c : Chains R SpineFace} (hc : IsFlagChain 4 c) : c = 0 := by
  classical
  ext l
  apply Finsupp.notMem_support_iff.mp
  intro hl
  obtain ⟨hn,hs⟩ := hc l hl
  obtain ⟨a,b,c,d,rfl⟩ : ∃ a b c d, l = [a,b,c,d] := by
    match l with
    | a :: b :: c :: d :: t =>
      have ht : t = [] := List.length_eq_zero_iff.mp (by simpa using hn)
      exact ⟨a,b,c,d,by rw [ht]⟩
    | [] | [_] | [_,_] | [_,_,_] => simp at hn
  have h₁ := List.pairwise_cons.mp hs
  have h₂ := List.pairwise_cons.mp h₁.2
  have h₃ := List.pairwise_cons.mp h₂.2
  exact spineFace_no_four a b c d (h₁.1 b (by simp)) (h₂.1 c (by simp)) (h₃.1 d (by simp))

def gaussBasisHom : GaussSL.{u} →* GaussBasis :=
  Matrix.SpecialLinearGroup.toGL.comp (Matrix.SpecialLinearGroup.map ULift.ringEquiv.toRingHom)

theorem gaussBasisHom_injective : Function.Injective gaussBasisHom.{u} := by
  intro x y h
  have e := Matrix.SpecialLinearGroup.toGL_injective h
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  exact ULift.ringEquiv.injective
    (congrArg (fun m : Matrix.SpecialLinearGroup (Fin 2) GaussianInt => m.val i j) e)

abbrev SpineFlag (n : ℕ) :=
  ULift.{u} {l : List SpineFace // l.length = n ∧ l.Pairwise (· < ·)}

def flagList {n : ℕ} (t : SpineFlag.{u} n) : List SpineFace := t.down.val

theorem flagList_injective {n : ℕ} : Function.Injective (@flagList.{u} n) := by
  intro t v h
  apply ULift.ext
  exact Subtype.ext h

theorem face_smul_lt (g : GaussBasis) {a b : SpineFace} (h : a < b) : g • a < g • b := by
  refine lt_of_le_of_ne (show g • a ≤ g • b from Set.image_mono h.le) ?_
  exact fun e => h.ne (MulAction.injective g e)

instance {n : ℕ} : MulAction GaussSL.{u} (SpineFlag.{u} n) where
  smul g t := ULift.up ⟨(flagList t).map (gaussBasisHom g • ·),
    (List.length_map _).trans t.down.property.1,
    List.pairwise_map.mpr (t.down.property.2.imp fun h => face_smul_lt _ h)⟩
  one_smul t := flagList_injective (by
    change (flagList t).map (gaussBasisHom 1 • ·) = _
    simp)
  mul_smul g h t := flagList_injective (by
    change (flagList t).map (gaussBasisHom (g * h) • ·) =
      ((flagList t).map (gaussBasisHom h • ·)).map (gaussBasisHom g • ·)
    simp [Function.comp_def,mul_smul])

theorem flag_finite_stabilizer {n : ℕ} (t : SpineFlag.{u} (n+1)) :
    Finite ↥(MulAction.stabilizer GaussSL.{u} t) := by
  cases he : flagList t with
  | nil =>
    have hn : (flagList t).length = n+1 := t.down.property.1
    simp [he] at hn
  | cons a l =>
    letI := spineFace_finite_stabilizer a
    let f (g : MulAction.stabilizer GaussSL.{u} t) :
        MulAction.stabilizer GaussBasis a := ⟨gaussBasisHom g.val,by
      have hh := congrArg flagList g.property
      change (flagList t).map (gaussBasisHom g.val • ·) = flagList t at hh
      rw [he,List.map_cons] at hh
      exact (List.cons.inj hh).1⟩
    exact Finite.of_injective f (fun x y h => Subtype.ext
      (gaussBasisHom_injective (congrArg Subtype.val h)))

abbrev SpineRep (n : ℕ) : Rep (ULift.{u} ℚ) GaussSL.{u} :=
  Rep.ofMulAction _ _ (SpineFlag.{u} n)

def flagLift {n : ℕ} : SpineRep.{u} n →ₗ[ULift.{u} ℚ] Chains (ULift.{u} ℚ) SpineFace :=
  (Finsupp.lmapDomain _ _ flagList).comp (MonoidAlgebra.coeffLinearEquiv _).toLinearMap

def flagRestrict {n : ℕ} : Chains (ULift.{u} ℚ) SpineFace →ₗ[ULift.{u} ℚ] SpineRep.{u} n :=
  (MonoidAlgebra.coeffLinearEquiv _).symm.toLinearMap.comp
    (Finsupp.lcomapDomain flagList flagList_injective)

theorem flagLift_injective {n : ℕ} :
    Function.Injective (@flagLift.{u} n) :=
  (Finsupp.mapDomain_injective flagList_injective).comp
    (MonoidAlgebra.coeffLinearEquiv (ULift.{u} ℚ)).injective

theorem flagLift_single {n : ℕ} (t : SpineFlag.{u} n) (r : ULift.{u} ℚ) :
    flagLift (MonoidAlgebra.single t r) = Finsupp.single (flagList t) r := by
  simp [flagLift]

theorem flagLift_supported {n : ℕ} (c : SpineRep.{u} n) :
    IsFlagChain n (flagLift c) := by
  classical
  intro l hl
  change l ∈ (Finsupp.mapDomain flagList (MonoidAlgebra.coeff c)).support at hl
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hl)
  exact t.down.property

theorem flagLift_restrict {n : ℕ} (c : Chains (ULift.{u} ℚ) SpineFace)
    (hc : IsFlagChain n c) : flagLift (flagRestrict c : SpineRep.{u} n) = c := by
  change Finsupp.mapDomain flagList ((MonoidAlgebra.coeffLinearEquiv _)
    ((MonoidAlgebra.coeffLinearEquiv _).symm
      (Finsupp.comapDomain flagList c flagList_injective.injOn))) = c
  rw [LinearEquiv.apply_symm_apply]
  apply Finsupp.mapDomain_comapDomain _ flagList_injective
  exact fun l hl => ⟨ULift.up ⟨l,hc l hl⟩,rfl⟩

theorem flagLift_smul {n : ℕ} (g : GaussSL.{u}) (c : SpineRep.{u} n) :
    flagLift ((SpineRep.{u} n).ρ g c) =
      relabel (gaussBasisHom g • ·) (flagLift c) := by
  have h : flagLift.comp ((SpineRep.{u} n).ρ g) =
      (relabel (gaussBasisHom g • ·)).comp flagLift := by
    apply MonoidAlgebra.lhom_ext'
    intro t
    apply LinearMap.ext
    intro r
    change flagLift (Representation.ofMulAction _ GaussSL.{u} (SpineFlag.{u} n) g
      (MonoidAlgebra.single t r)) =
      relabel (gaussBasisHom g • ·) (flagLift (MonoidAlgebra.single t r))
    rw [Representation.ofMulAction_single,flagLift_single,flagLift_single,relabel_single]
    rfl
  exact LinearMap.congr_fun h c

def flagDifferential (n : ℕ) : SpineRep.{u} (n+1) ⟶ SpineRep.{u} n := by
  let d := (flagRestrict.{u} (n := n)).comp (boundary.comp (flagLift (n := n+1)))
  refine Rep.ofHom ⟨d,fun g => ?_⟩
  apply LinearMap.ext
  intro c
  change d ((SpineRep.{u} (n+1)).ρ g c) = (SpineRep.{u} n).ρ g (d c)
  apply flagLift_injective
  have hd (x : SpineRep.{u} (n+1)) : flagLift (d x) = boundary (flagLift x) :=
    flagLift_restrict _ (boundary_isFlagChain (flagLift_supported x))
  rw [hd,flagLift_smul,flagLift_smul,hd,relabel_boundary]

theorem flagLift_differential (n : ℕ) (c : SpineRep.{u} (n+1)) :
    flagLift ((flagDifferential n).hom c) = boundary (flagLift c) :=
  flagLift_restrict _ (boundary_isFlagChain (flagLift_supported c))

theorem relabel_eval_nil {R V : Type*} [CommRing R] (f : V → V) (c : Chains R V) :
    relabel f c [] = c [] := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single l r => cases l <;> simp

def flagAugmentation : SpineRep.{u} 1 ⟶ trivQ GaussSL.{u} := by
  let L := (Finsupp.lapply []).comp (boundary.comp (flagLift (n := 1)))
  refine Rep.ofHom ⟨L,fun g => ?_⟩
  apply LinearMap.ext
  intro c
  change boundary (flagLift ((SpineRep.{u} 1).ρ g c)) [] =
    (Rep.trivial (ULift.{u} ℚ) GaussSL.{u} (ULift.{u} ℚ)).ρ g (boundary (flagLift c) [])
  rw [Rep.trivial_ρ_apply,flagLift_smul,← relabel_boundary,relabel_eval_nil]

theorem flagAugmentation_apply (c : SpineRep.{u} 1) :
    flagAugmentation.hom c = boundary (flagLift c) [] := rfl

theorem flagAugmentation_surjective : Function.Surjective flagAugmentation.{u}.hom := by
  intro q
  let t : SpineFlag.{u} 1 := ULift.up ⟨[squareAsFace 1],by simp⟩
  refine ⟨MonoidAlgebra.single t q,?_⟩
  rw [flagAugmentation_apply,flagLift_single,boundary_single]
  simp [flagList,t,boundarySimplex]

theorem flagDifferential_sq (n : ℕ) :
    flagDifferential.{u} (n+1) ≫ flagDifferential n = 0 := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  apply LinearMap.ext
  intro c
  change (flagDifferential n).hom ((flagDifferential (n+1)).hom c) = 0
  apply flagLift_injective
  rw [flagLift_differential n,flagLift_differential (n+1),boundary_boundary,map_zero]

theorem flagDifferential_aug :
    flagDifferential.{u} 1 ≫ flagAugmentation = 0 := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  apply LinearMap.ext
  intro c
  change flagAugmentation.hom ((flagDifferential 1).hom c) = 0
  rw [flagAugmentation_apply, flagLift_differential,boundary_boundary]
  rfl

theorem flagDifferential_exact (n : ℕ) :
    (ShortComplex.mk (flagDifferential.{u} (n+1)) (flagDifferential n)
      (flagDifferential_sq n)).Exact := by
  rw [← ShortComplex.exact_map_iff_of_faithful _
    (forget₂ (Rep (ULift.{u} ℚ) GaussSL.{u}) (ModuleCat (ULift.{u} ℚ))),
    ShortComplex.moduleCat_exact_iff]
  intro c hc
  change (SpineRep.{u} (n+1) : Type u) at c
  change (flagDifferential n).hom c = 0 at hc
  have hz : boundary (flagLift c) = 0 := by rw [← flagLift_differential,hc,map_zero]
  obtain ⟨d,hd,he⟩ := flagChain_fill (flagLift_supported c) hz
  refine ⟨flagRestrict d,flagLift_injective ?_⟩
  change flagLift ((flagDifferential (n+1)).hom (flagRestrict d)) = flagLift c
  rw [flagLift_differential,flagLift_restrict _ hd,he]

theorem flagAugmentation_exact :
    (ShortComplex.mk (flagDifferential.{u} 1) flagAugmentation flagDifferential_aug).Exact := by
  rw [← ShortComplex.exact_map_iff_of_faithful _
    (forget₂ (Rep (ULift.{u} ℚ) GaussSL.{u}) (ModuleCat (ULift.{u} ℚ))),
    ShortComplex.moduleCat_exact_iff]
  intro c hc
  change (SpineRep.{u} 1 : Type u) at c
  change flagAugmentation.hom c = 0 at hc
  have hz : boundary (flagLift c) = 0 := by
    apply Finsupp.ext
    intro l
    change boundary (flagLift c) l = 0
    by_cases h : l = []
    · subst l
      exact hc
    · apply Finsupp.notMem_support_iff.mp
      intro hl
      have hn := (boundary_isFlagChain (flagLift_supported c) l hl).1
      exact h (List.length_eq_zero_iff.mp hn)
  obtain ⟨d,hd,he⟩ := flagChain_fill (flagLift_supported c) hz
  refine ⟨flagRestrict d,flagLift_injective ?_⟩
  change flagLift ((flagDifferential 1).hom (flagRestrict d)) = flagLift c
  rw [flagLift_differential,flagLift_restrict _ hd,he]

theorem flagDifferential_top_injective : Function.Injective (flagDifferential.{u} 2).hom := by
  apply (LinearMap.ker_eq_bot.mp ?_)
  rw [LinearMap.ker_eq_bot']
  intro c hc
  change (flagDifferential 2).hom c = 0 at hc
  have hz : boundary (flagLift c) = 0 := by rw [← flagLift_differential,hc,map_zero]
  obtain ⟨d,hd,he⟩ := flagChain_fill (flagLift_supported c) hz
  rw [flagChain_four_zero hd,map_zero] at he
  exact flagLift_injective (he.symm.trans (map_zero _).symm)


private theorem gaussian_sl_vanishing :
    Subsingleton (groupHomology (trivQ GaussSL.{u}) 3) := by
  letI : CharZero (ULift.{u} ℚ) :=
    ⟨fun _ _ h => Nat.cast_injective (congrArg ULift.down h)⟩
  letI : Mono (flagDifferential.{u} 2) :=
    (Rep.mono_iff_injective _).2 flagDifferential_top_injective
  letI : Epi (flagAugmentation.{u}) :=
    (Rep.epi_iff_surjective _).2 flagAugmentation_surjective
  exact vanishes_from_permutation_resolution
    (fun t => flag_finite_stabilizer t) (fun t => flag_finite_stabilizer t)
    (fun t => flag_finite_stabilizer t) (flagDifferential 1) (flagDifferential 2)
    flagAugmentation flagDifferential_aug (flagDifferential_sq 1)
    flagAugmentation_exact (flagDifferential_exact 1) 0

private theorem gaussian_rank_two_vanishing :
    Subsingleton (groupHomology (trivQ GaussPSL.{u}) 3) := by
  let f : GaussSL.{u} →* GaussPSL.{u} :=
    QuotientGroup.mk' (Subgroup.center GaussSL.{u})
  letI : Finite f.ker := by
    change Finite (QuotientGroup.mk' (Subgroup.center GaussSL.{u})).ker
    rw [QuotientGroup.ker_mk']
    exact gaussCenterFinite
  letI : CharZero (ULift.{u} ℚ) :=
    ⟨fun _ _ h => Nat.cast_injective (congrArg ULift.down h)⟩
  let I := homology_iso_of_finite_ker (k := ULift.{u} ℚ) f
    (QuotientGroup.mk'_surjective _) 3
  letI := gaussian_sl_vanishing.{u}
  exact ((ModuleCat.mono_iff_injective I.hom).1 inferInstance).subsingleton

end

end GaussianSpine


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333719.main) :=
  refutes_with_gaussian_detector GaussianSpine.gaussian_rank_two_vanishing OctahedronFaces.idealDetector
