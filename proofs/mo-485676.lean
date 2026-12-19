import OMAStatements.S_mo_485676

open OMA.S_mo_485676

namespace OMA.P_mo_485676

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TensorProduct

noncomputable section

universe u v

lemma variety_of_iso {k : Type u} [Field k] {X Y : Scheme.{u}}
    {x : X ⟶ Affine k} {y : Y ⟶ Affine k} (e : X ≅ Y) (he : e.hom ≫ y = x)
    (hy : Variety y) : Variety x := by
  rcases hy with ⟨hred, hsep, hlft, hqc⟩
  have : AlgebraicGeometry.IsReduced Y := hred
  have : IsSeparated y := hsep
  have : LocallyOfFiniteType y := hlft
  have : QuasiCompact y := hqc
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact isReduced_of_isOpenImmersion e.hom
  · rw [← he]; infer_instance
  · rw [← he]; infer_instance
  · rw [← he]; infer_instance

lemma variety_affine {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
    [IsReduced R] [Algebra.FiniteType k R] :
    Variety (affineStructure k R) := by
  refine ⟨inferInstance, inferInstance, ?_, inferInstance⟩
  exact HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)

lemma variety_pt {k : Type u} [Field k] : Variety (𝟙 (Affine k)) := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

lemma pt_eq_affineStructure {k : Type u} [Field k] :
    𝟙 (Affine k) = affineStructure k k := by
  change 𝟙 (Spec (CommRingCat.of k)) = Spec.map (CommRingCat.ofHom (RingHom.id k))
  exact (Spec.map_id (CommRingCat.of k)).symm

lemma mu_mul_pt {k : Type u} [Field k] {A : Type v} [Ring A]
    {μ : Assignment k A} (hμ : MeasureLaws μ)
    {Y : Scheme.{u}} (y : Y ⟶ Affine k) (hy : Variety y) :
    μ y = μ y * μ (𝟙 (Affine k)) := by
  let e : pullback y (𝟙 (Affine k)) ≅ Y := asIso (pullback.fst y (𝟙 (Affine k)))
  have he : e.hom ≫ y = pullback.fst y (𝟙 (Affine k)) ≫ y := rfl
  have hvar : Variety (pullback.fst y (𝟙 (Affine k)) ≫ y) := variety_of_iso e he hy
  have hiso : μ (pullback.fst y (𝟙 (Affine k)) ≫ y) = μ y := hμ.iso _ _ e he
  exact hiso.symm.trans (hμ.mul y (𝟙 (Affine k)) hy variety_pt hvar)

lemma mu_pt_mul {k : Type u} [Field k] {A : Type v} [Ring A]
    {μ : Assignment k A} (hμ : MeasureLaws μ)
    {Y : Scheme.{u}} (y : Y ⟶ Affine k) (hy : Variety y) :
    μ y = μ (𝟙 (Affine k)) * μ y := by
  let e : pullback (𝟙 (Affine k)) y ≅ Y := asIso (pullback.snd (𝟙 (Affine k)) y)
  have he : e.hom ≫ y = pullback.fst (𝟙 (Affine k)) y ≫ 𝟙 (Affine k) := by
    rw [asIso_hom, ← pullback.condition]
  have hvar : Variety (pullback.fst (𝟙 (Affine k)) y ≫ 𝟙 (Affine k)) := variety_of_iso e he hy
  have hiso : μ (pullback.fst (𝟙 (Affine k)) y ≫ 𝟙 (Affine k)) = μ y := hμ.iso _ _ e he
  exact hiso.symm.trans (hμ.mul (𝟙 (Affine k)) y variety_pt hy hvar)

lemma mu_iso_of_algEquiv {k : Type u} [Field k] {A : Type v} [Ring A]
    {μ : Assignment k A} (hμ : MeasureLaws μ)
    {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (e : R ≃ₐ[k] S) :
    μ (affineStructure k S) = μ (affineStructure k R) := by
  let iso : Affine S ≅ Affine R :=
    { hom := affineMap e.toRingEquiv.toRingHom
      inv := affineMap e.symm.toRingEquiv.toRingHom
      hom_inv_id := by
        rw [← Spec.map_comp]
        have h : CommRingCat.ofHom e.symm.toRingEquiv.toRingHom ≫
            CommRingCat.ofHom e.toRingEquiv.toRingHom = 𝟙 _ := by
          ext x; simp
        rw [h, Spec.map_id]
      inv_hom_id := by
        rw [← Spec.map_comp]
        have h : CommRingCat.ofHom e.toRingEquiv.toRingHom ≫
            CommRingCat.ofHom e.symm.toRingEquiv.toRingHom = 𝟙 _ := by
          ext x; simp
        rw [h, Spec.map_id] }
  apply hμ.iso (affineStructure k S) (affineStructure k R) iso
  dsimp [iso, affineStructure, affineMap]
  rw [← Spec.map_comp]
  congr 1
  ext x
  simp

lemma mu_cut_principal {k : Type u} [Field k] {A : Type v} [Ring A]
    {μ : Assignment k A} (hμ : MeasureLaws μ)
    (R : Type u) [CommRing R] [Algebra k R] (f : R)
    (hR : Variety (affineStructure k R))
    (hQ : Variety (affineStructure k (R ⧸ Ideal.span {f})))
    (hL : Variety (affineStructure k (Localization.Away f))) :
    μ (affineStructure k R) =
      μ (affineStructure k (R ⧸ Ideal.span {f})) +
      μ (affineStructure k (Localization.Away f)) := by
  let i : Affine (R ⧸ Ideal.span {f}) ⟶ Affine R :=
    affineMap (Ideal.Quotient.mk (Ideal.span {f}))
  let j : Affine (Localization.Away f) ⟶ Affine R :=
    affineMap (algebraMap R (Localization.Away f))
  have hi_comp : i ≫ affineStructure k R = affineStructure k (R ⧸ Ideal.span {f}) := by
    dsimp [i, affineStructure, affineMap]
    rw [← Spec.map_comp]
    rfl
  have hj_comp : j ≫ affineStructure k R = affineStructure k (Localization.Away f) := by
    dsimp [j, affineStructure, affineMap]
    rw [← Spec.map_comp]
    rfl
  have hci : IsClosedImmersion i :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hoi : IsOpenImmersion j := inferInstance
  have hrange : Set.range i = (Set.range j)ᶜ := by
    change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {f}))) =
      (Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away f))))ᶜ
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
      Ideal.mk_ker, PrimeSpectrum.localization_away_comap_range (Localization.Away f) f,
      PrimeSpectrum.zeroLocus_span, PrimeSpectrum.basicOpen_eq_zeroLocus_compl, compl_compl]
  have hcut := hμ.cut (affineStructure k R) i j hR (by rwa [hi_comp]) (by rwa [hj_comp])
    hci hoi hrange
  rwa [hi_comp, hj_comp] at hcut

lemma mu_pts_zero {k : Type u} [Field k] {A : Type v} [Ring A]
    {μ : Assignment k A} (hμ : MeasureLaws μ) :
    μ (affineStructure k (Fin 0 → k)) = 0 := by
  have hker0 : RingHom.ker (AlgHom.id k k).toRingHom = Ideal.span {(0 : k)} := by
    ext x; simp
  have hQ_equiv : (k ⧸ Ideal.span {(0 : k)}) ≃ₐ[k] k :=
    (Ideal.quotientEquivAlgOfEq k hker0.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := AlgHom.id k k) Function.surjective_id)
  have : Subsingleton (Localization.Away (0 : k)) :=
    IsLocalization.subsingleton (M := Submonoid.powers (0 : k)) ⟨1, pow_one 0⟩
  have hL_equiv : Localization.Away (0 : k) ≃ₐ[k] (Fin 0 → k) :=
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => 0
      left_inv := fun x => Subsingleton.elim _ _
      right_inv := fun x => funext fun i => Fin.elim0 i
      map_mul' := fun _ _ => funext fun i => Fin.elim0 i
      map_add' := fun _ _ => funext fun i => Fin.elim0 i
      commutes' := fun _ => funext fun i => Fin.elim0 i }
  have hR : Variety (affineStructure k k) := variety_affine k
  have hQ : Variety (affineStructure k (k ⧸ Ideal.span {(0 : k)})) := by
    have : IsReduced (k ⧸ Ideal.span {(0 : k)}) :=
      isReduced_of_injective hQ_equiv.toRingHom hQ_equiv.injective
    have : Algebra.FiniteType k (k ⧸ Ideal.span {(0 : k)}) :=
      Algebra.FiniteType.equiv inferInstance hQ_equiv.symm
    exact variety_affine _
  have hL : Variety (affineStructure k (Localization.Away (0 : k))) := by
    have : IsReduced (Localization.Away (0 : k)) :=
      isReduced_of_injective hL_equiv.toRingHom hL_equiv.injective
    have : Algebra.FiniteType k (Localization.Away (0 : k)) :=
      Algebra.FiniteType.equiv inferInstance hL_equiv.symm
    exact variety_affine _
  have hcut := mu_cut_principal hμ k (0 : k) hR hQ hL
  rw [mu_iso_of_algEquiv hμ hQ_equiv.symm, mu_iso_of_algEquiv hμ hL_equiv.symm] at hcut
  exact add_left_cancel (a := μ (affineStructure k k)) (by simpa using hcut.symm)

lemma mu_pts_succ {k : Type u} [Field k] {A : Type v} [Ring A]
    {μ : Assignment k A} (hμ : MeasureLaws μ) (n : ℕ) :
    μ (affineStructure k (Fin (n + 1) → k)) =
      μ (𝟙 (Affine k)) + μ (affineStructure k (Fin n → k)) := by
  let eSplit : (Fin (n + 1) → k) ≃ₐ[k] k × (Fin n → k) :=
    { toFun := fun f => (f 0, fun i => f i.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun f => by ext i; refine Fin.cases ?_ ?_ i <;> simp
      right_inv := fun p => by ext <;> simp
      map_mul' := fun _ _ => by ext <;> simp
      map_add' := fun _ _ => by ext <;> simp
      commutes' := fun _ => by ext <;> simp }
  let R := k × (Fin n → k)
  let f : R := (0, 1)
  have hker : RingHom.ker (AlgHom.fst k k (Fin n → k)).toRingHom = Ideal.span {f} := by
    ext ⟨a, b⟩
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.fst_apply,
      Ideal.mem_span_singleton, dvd_def]
    constructor
    · intro ha
      refine ⟨(0, b), ?_⟩
      ext <;> simp [f, ha]
    · rintro ⟨⟨c, d⟩, h⟩
      have h1 := congr_arg Prod.fst h
      simpa [f] using h1
  have hQ_equiv : (R ⧸ Ideal.span {f}) ≃ₐ[k] k :=
    (Ideal.quotientEquivAlgOfEq k hker.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := AlgHom.fst k k (Fin n → k)) fun x => ⟨(x, 0), rfl⟩)
  letI : Algebra R (Fin n → k) := (RingHom.snd k (Fin n → k)).toAlgebra
  have : IsScalarTower k R (Fin n → k) := IsScalarTower.of_algebraMap_eq' rfl
  have hLoc : IsLocalization.Away f (Fin n → k) := IsLocalization.away_snd
  have hL_equiv : Localization.Away f ≃ₐ[k] (Fin n → k) :=
    (IsLocalization.algEquiv (Submonoid.powers f) (Localization.Away f) (Fin n → k)).restrictScalars k
  have hR_var : Variety (affineStructure k R) := by
    have : IsReduced R := isReduced_of_injective eSplit.symm.toRingHom eSplit.symm.injective
    have : Algebra.FiniteType k R := Algebra.FiniteType.equiv inferInstance eSplit
    exact variety_affine R
  have hQ_var : Variety (affineStructure k (R ⧸ Ideal.span {f})) := by
    have : IsReduced (R ⧸ Ideal.span {f}) :=
      isReduced_of_injective hQ_equiv.toRingHom hQ_equiv.injective
    have : Algebra.FiniteType k (R ⧸ Ideal.span {f}) :=
      Algebra.FiniteType.equiv inferInstance hQ_equiv.symm
    exact variety_affine _
  have hL_var : Variety (affineStructure k (Localization.Away f)) := by
    have : IsReduced (Localization.Away f) :=
      isReduced_of_injective hL_equiv.toRingHom hL_equiv.injective
    have : Algebra.FiniteType k (Localization.Away f) :=
      Algebra.FiniteType.equiv inferInstance hL_equiv.symm
    exact variety_affine _
  have hcut := mu_cut_principal hμ R f hR_var hQ_var hL_var
  rw [mu_iso_of_algEquiv hμ eSplit, mu_iso_of_algEquiv hμ hQ_equiv.symm,
    mu_iso_of_algEquiv hμ hL_equiv.symm, ← pt_eq_affineStructure] at hcut
  exact hcut

lemma mu_pts {k : Type u} [Field k] {A : Type v} [Ring A]
    {μ : Assignment k A} (hμ : MeasureLaws μ) (n : ℕ) :
    μ (affineStructure k (Fin n → k)) = n • μ (𝟙 (Affine k)) := by
  induction n with
  | zero => simpa using mu_pts_zero hμ
  | succ n ih =>
    rw [mu_pts_succ hμ n, ih, succ_nsmul']

lemma mu_pts_mul {k : Type u} [Field k] {A : Type v} [Ring A]
    {μ : Assignment k A} (hμ : MeasureLaws μ) (n : ℕ)
    {Y : Scheme.{u}} (y : Y ⟶ Affine k) (hy : Variety y) :
    μ (affineStructure k (Fin n → k)) * μ y = n • μ y := by
  rw [mu_pts hμ n, smul_mul_assoc, ← mu_pt_mul hμ y hy]

lemma isEtale_adjoinRoot {R : Type u} [CommRing R] (Q : R[X]) (hQ : Q.Monic)
    (hQ' : IsUnit (aeval (AdjoinRoot.root Q) (derivative Q))) :
    Algebra.Etale R (AdjoinRoot Q) := by
  let P : StandardEtalePair R := ⟨Q, hQ, derivative Q, ⟨1, 0, 1, by simp⟩⟩
  have hunit : IsUnit (AdjoinRoot.mk Q (derivative Q)) := by
    rwa [← AdjoinRoot.aeval_eq]
  let e₁ : P.Ring ≃ₐ[R] Localization.Away (AdjoinRoot.mk Q (derivative Q)) :=
    P.equivAwayAdjoinRoot
  let e₂ : Localization.Away (AdjoinRoot.mk Q (derivative Q)) ≃ₐ[R] AdjoinRoot Q :=
    ((IsLocalization.atUnits (AdjoinRoot Q) (Submonoid.powers (AdjoinRoot.mk Q (derivative Q)))
      (S := Localization.Away (AdjoinRoot.mk Q (derivative Q)))
      (by rintro _ ⟨n, rfl⟩; exact hunit.pow n)).symm).restrictScalars R
  exact Algebra.Etale.of_equiv (e₁.trans e₂)

lemma etaleMul_of_adjoinRoot {k : Type u} [Field k] {A : Type v} [Ring A]
    {μ : Assignment k A} (hμ : MeasureLaws μ)
    (R S : Type u) [CommRing R] [CommRing S] [Nontrivial R]
    [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    [IsReduced R] [IsReduced S] [Algebra.FiniteType k R] [Algebra.FiniteType k S]
    (Q : R[X]) (hQ : Q.Monic) (d : ℕ) (hd : Q.natDegree = d)
    (hQ' : IsUnit (aeval (AdjoinRoot.root Q) (derivative Q)))
    (eS : AdjoinRoot Q ≃ₐ[R] S) :
    μ (affineStructure k S) = d • μ (affineStructure k R) := by
  have : Algebra.Etale R (AdjoinRoot Q) := isEtale_adjoinRoot Q hQ hQ'
  have : Algebra.Etale R S := Algebra.Etale.of_equiv eS
  let pb := AdjoinRoot.powerBasis' hQ
  let bS : Module.Basis (Fin pb.dim) R S := pb.basis.map eS.toLinearEquiv
  have : Module.Free R S := Module.Free.of_basis bS
  have : Module.Finite R S := Module.Finite.of_basis bS
  have hfinrank : Module.finrank R S = d := by
    rw [Module.finrank_eq_card_basis bS, Fintype.card_fin]
    exact hd
  have hrank : Module.rankAtStalk (R := R) S = d := by
    ext p
    rw [Module.rankAtStalk_eq_finrank_of_free, hfinrank]
  obtain ⟨T, _, _, _, _, _, hT⟩ := Algebra.IsFiniteSplit.exists_tensorProduct_of_etale (R := R) (S := S) hrank
  let : Algebra k T := Algebra.compHom T (algebraMap k R)
  have : IsScalarTower k R T := IsScalarTower.of_algebraMap_eq' rfl
  have hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap R T)) :=
    PrimeSpectrum.comap_surjective_of_faithfullyFlat
  have : Nontrivial T := by
    obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
    obtain ⟨q, _⟩ := hsurj p
    exact nontrivial_of_ne 0 1 (fun h => q.isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ (by rw [← h]; exact q.asIdeal.zero_mem) isUnit_one))
  obtain ⟨m, ⟨eTS⟩⟩ := hT.nonempty_algEquiv_fun
  have hmd : m = d := by
    have h1 : Module.finrank T (T ⊗[R] S) = m := by
      rw [eTS.toLinearEquiv.finrank_eq, Module.finrank_pi, Fintype.card_fin]
    have h2 : Module.finrank T (T ⊗[R] S) = d := by
      rw [Module.finrank_eq_card_basis (bS.baseChange T), Fintype.card_fin]
      exact hd
    exact h1.symm.trans h2
  subst hmd
  let eAlg : (T ⊗[R] S) ≃ₐ[T] (T ⊗[k] (Fin m → k)) :=
    eTS.trans (Algebra.TensorProduct.piScalarRight k T T (Fin m)).symm
  let y : Affine R ⟶ Affine k := affineStructure k R
  let f : Affine S ⟶ Affine R := affineMap (algebraMap R S)
  let z : Affine (Fin m → k) ⟶ Affine k := affineStructure k (Fin m → k)
  let g : Affine T ⟶ Affine R := affineMap (algebraMap R T)
  have hfy : f ≫ y = affineStructure k S := by
    dsimp [f, y, affineStructure, affineMap]
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact (IsScalarTower.algebraMap_apply k R S x).symm
  have hgy : g ≫ y = affineStructure k T := by
    dsimp [g, y, affineStructure, affineMap]
    rw [← Spec.map_comp]
    rfl
  have het : Etale g := HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance)
  have hgsurj : Surjective g := by
    rw [AlgebraicGeometry.surjective_iff]
    exact hsurj
  have hELP : EtaleLocalProduct y f z := by
    refine ⟨Affine T, g, het, hgsurj, ?_⟩
    let iso1 : pullback (g ≫ y) z ≅ pullback (affineStructure k T) z :=
      pullback.congrHom hgy rfl
    let iso2 : pullback (affineStructure k T) z ≅ Affine (T ⊗[k] (Fin m → k)) :=
      pullbackSpecIso k T (Fin m → k)
    let iso3 : Affine (T ⊗[k] (Fin m → k)) ≅ Affine (T ⊗[R] S) :=
      { hom := affineMap eAlg.toRingEquiv.toRingHom
        inv := affineMap eAlg.symm.toRingEquiv.toRingHom
        hom_inv_id := by
          rw [← Spec.map_comp]
          have h : CommRingCat.ofHom eAlg.symm.toRingEquiv.toRingHom ≫
              CommRingCat.ofHom eAlg.toRingEquiv.toRingHom = 𝟙 _ := by
            apply CommRingCat.hom_ext; apply RingHom.ext; intro x; simp
          rw [h, Spec.map_id]
        inv_hom_id := by
          rw [← Spec.map_comp]
          have h : CommRingCat.ofHom eAlg.toRingEquiv.toRingHom ≫
              CommRingCat.ofHom eAlg.symm.toRingEquiv.toRingHom = 𝟙 _ := by
            apply CommRingCat.hom_ext; apply RingHom.ext; intro x; simp
          rw [h, Spec.map_id] }
    let iso4 : Affine (T ⊗[R] S) ≅ pullback g f := (pullbackSpecIso R T S).symm
    refine ⟨iso1 ≪≫ iso2 ≪≫ iso3 ≪≫ iso4, ?_⟩
    dsimp [iso1, iso2, iso3, iso4]
    rw [Category.assoc, Category.assoc, Category.assoc, pullbackSpecIso_inv_fst]
    have hmid : affineMap eAlg.toRingEquiv.toRingHom ≫
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := T) (B := S))) =
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := T) (B := Fin m → k))) := by
      dsimp [affineMap]
      rw [← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext; apply RingHom.ext; intro t
      exact eAlg.commutes t
    erw [hmid]
    rw [← pullbackSpecIso_inv_fst, Iso.hom_inv_id_assoc]
    simp only [pullback.congrHom, pullback.map, Category.comp_id]
    exact pullback.lift_fst _ _ _
  have hy_var : Variety y := variety_affine R
  have hfy_var : Variety (f ≫ y) := by rw [hfy]; exact variety_affine S
  have hz_var : Variety z := variety_affine (Fin m → k)
  have hem := hμ.etaleMul y f z hy_var hfy_var hz_var hELP
  rw [hfy] at hem
  rw [hem, mu_pts_mul hμ m y hy_var]

lemma mu_A1_cut {k : Type u} [Field k] {A : Type v} [Ring A]
    {μ : Assignment k A} (hμ : MeasureLaws μ) :
    μ (affineStructure k k[X]) =
      μ (𝟙 (Affine k)) + μ (affineStructure k (Localization.Away (X : k[X]))) := by
  have hker : RingHom.ker (aeval (0 : k) : k[X] →ₐ[k] k).toRingHom = Ideal.span {(X : k[X])} := by
    ext p
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      aeval_def, eval₂_eq_eval_map, Ideal.mem_span_singleton]
    simp [X_dvd_iff, coeff_zero_eq_eval_zero]
  have hQ_equiv : (k[X] ⧸ Ideal.span {(X : k[X])}) ≃ₐ[k] k :=
    (Ideal.quotientEquivAlgOfEq k hker.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := (aeval (0 : k) : k[X] →ₐ[k] k))
        fun c => ⟨C c, by simp⟩)
  have hR_var : Variety (affineStructure k k[X]) := variety_affine k[X]
  have hQ_var : Variety (affineStructure k (k[X] ⧸ Ideal.span {(X : k[X])})) := by
    have : IsReduced (k[X] ⧸ Ideal.span {(X : k[X])}) :=
      isReduced_of_injective hQ_equiv.toRingHom hQ_equiv.injective
    have : Algebra.FiniteType k (k[X] ⧸ Ideal.span {(X : k[X])}) :=
      Algebra.FiniteType.equiv inferInstance hQ_equiv.symm
    exact variety_affine _
  have hL_var : Variety (affineStructure k (Localization.Away (X : k[X]))) :=
    variety_affine _
  have hcut := mu_cut_principal hμ k[X] (X : k[X]) hR_var hQ_var hL_var
  rw [mu_iso_of_algEquiv hμ hQ_equiv.symm, ← pt_eq_affineStructure] at hcut
  exact hcut

lemma rel_artinSchreier {k : Type u} [Field k] {A : Type v} [Ring A]
    (p : ℕ) (hp : p.Prime) [CharP k p]
    {μ : Assignment k A} (hμ : MeasureLaws μ) :
    μ (affineStructure k k[X]) = p • μ (affineStructure k k[X]) := by
  let Q : (k[X])[X] := X ^ p - X - C (X : k[X])
  have hdeg1 : (X + C (X : k[X]) : (k[X])[X]).natDegree < (X ^ p : (k[X])[X]).natDegree := by
    rw [natDegree_X_pow]
    calc (X + C (X : k[X]) : (k[X])[X]).natDegree
        ≤ max (X : (k[X])[X]).natDegree (C (X : k[X])).natDegree := natDegree_add_le _ _
      _ = 1 := by simp
      _ < p := hp.one_lt
  have hQ_eq : Q = X ^ p - (X + C (X : k[X])) := by dsimp [Q]; ring
  have hQ_monic : Q.Monic := by
    rw [hQ_eq]
    exact (monic_X_pow p).sub_of_left (degree_lt_degree hdeg1)
  have hQ_deg : Q.natDegree = p := by
    rw [hQ_eq, natDegree_sub_eq_left_of_natDegree_lt hdeg1, natDegree_X_pow]
  have hQ_deriv : derivative Q = -1 := by
    dsimp [Q]
    rw [derivative_sub, derivative_sub, derivative_X_pow, derivative_X, derivative_C, sub_zero]
    simp
  have hQ' : IsUnit (aeval (AdjoinRoot.root Q) (derivative Q)) := by
    rw [hQ_deriv, map_neg, map_one]
    exact isUnit_one.neg
  let φ : k[X] →ₐ[k] k[X] := aeval (X ^ p - X : k[X])
  have hroot : eval₂ φ.toRingHom (X : k[X]) Q = 0 := by
    dsimp [Q]
    simp [φ]
  let toS_ring : AdjoinRoot Q →+* k[X] := AdjoinRoot.lift φ.toRingHom (X : k[X]) hroot
  have htoS_k : ∀ c : k, toS_ring (algebraMap k (AdjoinRoot Q) c) = algebraMap k k[X] c := by
    intro c
    change AdjoinRoot.lift φ.toRingHom (X : k[X]) hroot (AdjoinRoot.of Q (C c)) = C c
    simp [φ]
  let toS : AdjoinRoot Q →ₐ[k] k[X] :=
    { toFun := toS_ring
      map_one' := map_one _
      map_mul' := map_mul _
      map_zero' := map_zero _
      map_add' := map_add _
      commutes' := htoS_k }
  let fromS : k[X] →ₐ[k] AdjoinRoot Q := aeval (AdjoinRoot.root Q)
  have hcomp1 : toS.comp fromS = AlgHom.id k k[X] := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply, fromS, aeval_X]
    exact AdjoinRoot.lift_root hroot
  have hcomp2 : fromS.comp toS = AlgHom.id k (AdjoinRoot Q) := by
    apply AlgHom.ext; intro z
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective z
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | monomial n r =>
      have h1 : AdjoinRoot.mk Q (monomial n r) =
          AdjoinRoot.of Q r * AdjoinRoot.root Q ^ n := by
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      rw [h1]
      simp only [AlgHom.comp_apply, AlgHom.id_apply, map_mul, map_pow]
      have hroot_eq : fromS (toS (AdjoinRoot.root Q)) = AdjoinRoot.root Q := by
        change aeval (AdjoinRoot.root Q) (AdjoinRoot.lift φ.toRingHom (X : k[X]) hroot (AdjoinRoot.root Q)) = _
        rw [AdjoinRoot.lift_root hroot, aeval_X]
      rw [hroot_eq]
      congr 1
      have hto_of : toS (AdjoinRoot.of Q r) = φ r := AdjoinRoot.lift_of hroot
      rw [hto_of]
      clear h1 hto_of
      change aeval (AdjoinRoot.root Q) (φ r) = AdjoinRoot.of Q r
      induction r using Polynomial.induction_on' with
      | add r₁ r₂ hr₁ hr₂ =>
        rw [map_add, map_add, map_add, hr₁, hr₂]
      | monomial m c =>
        simp only [φ, aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        have hr : AdjoinRoot.root Q ^ p - AdjoinRoot.root Q = AdjoinRoot.of Q (X : k[X]) := by
          have h0 : aeval (AdjoinRoot.root Q) Q = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
          dsimp [Q] at h0
          simp only [map_sub, map_pow, aeval_X, aeval_C] at h0
          exact sub_eq_zero.mp h0
        rw [map_smul, map_pow, map_sub, map_pow, aeval_X, hr, ← map_pow]
        change c • AdjoinRoot.of Q (X ^ m) = AdjoinRoot.of Q (monomial m c)
        rw [← C_mul_X_pow_eq_monomial, map_mul, Algebra.smul_def]
        rfl
  let eS : AdjoinRoot Q ≃ₐ[k] k[X] := AlgEquiv.ofAlgHom toS fromS hcomp1 hcomp2
  have : IsReduced (AdjoinRoot Q) := isReduced_of_injective eS.toRingHom eS.injective
  have : Algebra.FiniteType k (AdjoinRoot Q) := Algebra.FiniteType.equiv inferInstance eS.symm
  have hrel := etaleMul_of_adjoinRoot hμ k[X] (AdjoinRoot Q) Q hQ_monic p hQ_deg hQ' AlgEquiv.refl
  rwa [mu_iso_of_algEquiv hμ eS.symm] at hrel

lemma rel_cover_R1_R2 {k : Type u} [Field k] {A : Type v} [Ring A]
    {μ : Assignment k A} (hμ : MeasureLaws μ)
    (P : k[X]) (d : ℕ) (hP_monic : P.Monic) (hP_deg : P.natDegree = d) (hd : 1 ≤ d)
    (hP_unit : IsUnit (algebraMap k[X] (Localization.Away ((X : k[X]) * (X - 1))) P))
    (hP_deriv_unit : IsUnit (algebraMap k[X] (Localization.Away ((X : k[X]) * (X - 1))) (derivative P)))
    (hP_X_dvd : (X : k[X]) ∣ P) (hP_X1_dvd : (X - 1 : k[X]) ∣ P) :
    μ (affineStructure k (Localization.Away ((X : k[X]) * (X - 1)))) =
      d • μ (affineStructure k (Localization.Away (X : k[X]))) := by
  let R₁ := Localization.Away (X : k[X])
  let R₂ := Localization.Away ((X : k[X]) * (X - 1))
  let φ0 : k[X] →ₐ[k] R₂ := aeval (algebraMap k[X] R₂ P)
  have hφ0X : IsUnit (φ0 X) := by simpa [φ0] using hP_unit
  let φ : R₁ →ₐ[k] R₂ := (IsLocalization.Away.liftAlgHom (X : k[X]) (f := φ0) hφ0X).restrictScalars k
  let : Algebra R₁ R₂ := φ.toRingHom.toAlgebra
  have : IsScalarTower k R₁ R₂ := IsScalarTower.of_algebraMap_eq' (by
    ext c
    exact (φ.commutes c).symm)
  have : Nontrivial R₁ := by
    have hX1 : IsUnit (aeval (1 : k) (X : k[X])) := by simp
    let ev1 : R₁ →+* k := (IsLocalization.Away.liftAlgHom (X : k[X]) (f := (aeval (1 : k) : k[X] →ₐ[k] k)) hX1).toRingHom
    exact RingHom.domain_nontrivial ev1
  let Q : R₁[X] := P.map (algebraMap k R₁) - C (algebraMap k[X] R₁ X)
  have hPmap_monic : (P.map (algebraMap k R₁)).Monic := hP_monic.map _
  have hPmap_deg : (P.map (algebraMap k R₁)).natDegree = d := by
    rw [hP_monic.natDegree_map, hP_deg]
  have hQ_monic : Q.Monic := by
    dsimp [Q]
    refine hPmap_monic.sub_of_left ?_
    rw [degree_eq_natDegree hPmap_monic.ne_zero, hPmap_deg]
    exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hd)
  have hQ_deg : Q.natDegree = d := by
    dsimp [Q]
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · exact hPmap_deg
    · rw [hPmap_deg, natDegree_C]; omega
  have hroot_R2 : aeval (algebraMap k[X] R₂ X) Q = 0 := by
    dsimp [Q]
    rw [map_sub, aeval_map_algebraMap, aeval_C]
    have h1 : aeval (algebraMap k[X] R₂ X) P = algebraMap k[X] R₂ P := by
      have : (aeval (algebraMap k[X] R₂ X) : k[X] →ₐ[k] R₂) = IsScalarTower.toAlgHom k k[X] R₂ := by
        apply Polynomial.algHom_ext; simp
      exact AlgHom.congr_fun this P
    have h2 : algebraMap R₁ R₂ (algebraMap k[X] R₁ X) = algebraMap k[X] R₂ P := by
      change φ (algebraMap k[X] R₁ X) = algebraMap k[X] R₂ P
      simp [φ, φ0]
    rw [h1, h2, sub_self]
  let toS : AdjoinRoot Q →ₐ[R₁] R₂ :=
    AdjoinRoot.liftAlgHom Q (Algebra.ofId R₁ R₂) (algebraMap k[X] R₂ X) hroot_R2
  let α : AdjoinRoot Q := AdjoinRoot.root Q
  have hPα : aeval α P = algebraMap R₁ (AdjoinRoot Q) (algebraMap k[X] R₁ X) := by
    have h0 : aeval α Q = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    dsimp [Q] at h0
    rw [map_sub, aeval_map_algebraMap, aeval_C] at h0
    exact sub_eq_zero.mp h0
  have hPα_unit : IsUnit (aeval α P) := by
    rw [hPα]
    exact (IsLocalization.Away.algebraMap_isUnit (X : k[X])).map (algebraMap R₁ (AdjoinRoot Q))
  have hXα_unit : IsUnit (aeval α (X : k[X])) := by
    rcases hP_X_dvd with ⟨q, hq⟩
    rw [hq, map_mul] at hPα_unit
    exact isUnit_of_mul_isUnit_left hPα_unit
  have hX1α_unit : IsUnit (aeval α (X - 1 : k[X])) := by
    rcases hP_X1_dvd with ⟨q, hq⟩
    rw [hq, map_mul] at hPα_unit
    exact isUnit_of_mul_isUnit_left hPα_unit
  have hXX1_unit : IsUnit (aeval α ((X : k[X]) * (X - 1))) := by
    rw [map_mul]
    exact hXα_unit.mul hX1α_unit
  let fromS_k : R₂ →ₐ[k] AdjoinRoot Q :=
    (IsLocalization.Away.liftAlgHom ((X : k[X]) * (X - 1)) (f := aeval α) hXX1_unit).restrictScalars k
  have hfromS_R1 : ∀ r : R₁, fromS_k (algebraMap R₁ R₂ r) = algebraMap R₁ (AdjoinRoot Q) r := by
    intro r
    obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, hr⟩ := IsLocalization.surj (Submonoid.powers (X : k[X])) r
    have hunit : IsUnit (algebraMap k[X] R₁ ((X : k[X]) ^ n)) := by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (X : k[X])).pow n
    apply (hunit.map (algebraMap R₁ (AdjoinRoot Q))).mul_right_cancel
    rw [← map_mul, hr]
    have h1 : fromS_k (algebraMap R₁ R₂ (algebraMap k[X] R₁ (X ^ n))) =
        algebraMap R₁ (AdjoinRoot Q) (algebraMap k[X] R₁ (X ^ n)) := by
      have hφX : φ (algebraMap k[X] R₁ (X ^ n)) = algebraMap k[X] R₂ (P ^ n) := by
        change IsLocalization.Away.lift (X : k[X]) hφ0X (algebraMap k[X] R₁ (X ^ n)) = _
        rw [IsLocalization.Away.lift_eq]
        change φ0 (X ^ n) = _
        simp [φ0]
      change fromS_k (φ (algebraMap k[X] R₁ (X ^ n))) = _
      rw [hφX, map_pow, map_pow]
      have hP_from : fromS_k (algebraMap k[X] R₂ P) = aeval α P := by
        change IsLocalization.Away.lift ((X : k[X]) * (X - 1)) hXX1_unit (algebraMap k[X] R₂ P) = _
        rw [IsLocalization.Away.lift_eq]; rfl
      rw [hP_from, hPα, ← map_pow, ← map_pow]
    rw [← h1, ← map_mul, ← map_mul, hr]
    change fromS_k (φ (algebraMap k[X] R₁ p)) = algebraMap R₁ (AdjoinRoot Q) (algebraMap k[X] R₁ p)
    have hφp : φ (algebraMap k[X] R₁ p) = φ0 p := by
      change IsLocalization.Away.lift (X : k[X]) hφ0X (algebraMap k[X] R₁ p) = _
      rw [IsLocalization.Away.lift_eq]; rfl
    rw [hφp]
    clear hφp hr
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      rw [map_add, map_add, map_add, map_add, hp₁, hp₂]
    | monomial m c =>
      have hP_from : fromS_k (algebraMap k[X] R₂ P) = aeval α P := by
        change IsLocalization.Away.lift ((X : k[X]) * (X - 1)) hXX1_unit (algebraMap k[X] R₂ P) = _
        rw [IsLocalization.Away.lift_eq]; rfl
      rw [show φ0 (monomial m c) = c • (algebraMap k[X] R₂ P) ^ m by
        simp [φ0, aeval_monomial, Algebra.smul_def]]
      rw [map_smul, map_pow, hP_from, hPα, ← map_pow, ← map_pow,
        Algebra.smul_def, IsScalarTower.algebraMap_apply k R₁ (AdjoinRoot Q),
        ← map_mul, IsScalarTower.algebraMap_apply k k[X] R₁,
        ← map_mul, ← C_mul_X_pow_eq_monomial]
      rfl
  let fromS : R₂ →ₐ[R₁] AdjoinRoot Q :=
    { toFun := fromS_k
      map_one' := map_one _
      map_mul' := map_mul _
      map_zero' := map_zero _
      map_add' := map_add _
      commutes' := hfromS_R1 }
  have hcomp1 : toS.comp fromS = AlgHom.id R₁ R₂ := by
    apply AlgHom.ext; intro y
    obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, hy⟩ := IsLocalization.surj (Submonoid.powers ((X : k[X]) * (X - 1))) y
    have hunit : IsUnit (algebraMap k[X] R₂ (((X : k[X]) * (X - 1)) ^ n)) := by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit ((X : k[X]) * (X - 1))).pow n
    apply hunit.mul_right_cancel
    have hto_from_poly : ∀ q : k[X], toS (fromS (algebraMap k[X] R₂ q)) = algebraMap k[X] R₂ q := by
      intro q
      have hfrom_poly : fromS (algebraMap k[X] R₂ q) = aeval α q := by
        change IsLocalization.Away.lift ((X : k[X]) * (X - 1)) hXX1_unit (algebraMap k[X] R₂ q) = _
        rw [IsLocalization.Away.lift_eq]; rfl
      rw [hfrom_poly]
      clear hfrom_poly
      have htoα : toS α = algebraMap k[X] R₂ X :=
        AdjoinRoot.liftAlgHom_root Q (Algebra.ofId R₁ R₂) (algebraMap k[X] R₂ X) hroot_R2
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ h₁ h₂ =>
        rw [map_add, map_add, map_add, h₁, h₂]
      | monomial m c =>
        rw [aeval_monomial, map_mul, map_pow, htoα,
          IsScalarTower.algebraMap_apply k R₁ (AdjoinRoot Q), toS.commutes,
          ← IsScalarTower.algebraMap_apply k R₁ R₂,
          IsScalarTower.algebraMap_apply k k[X] R₂,
          ← C_mul_X_pow_eq_monomial, map_mul, map_pow]
        rfl
    have h1 := hto_from_poly (((X : k[X]) * (X - 1)) ^ n)
    have h2 := hto_from_poly p
    calc toS (fromS y) * algebraMap k[X] R₂ (((X : k[X]) * (X - 1)) ^ n)
        = toS (fromS y) * toS (fromS (algebraMap k[X] R₂ (((X : k[X]) * (X - 1)) ^ n))) := by rw [h1]
      _ = toS (fromS (y * algebraMap k[X] R₂ (((X : k[X]) * (X - 1)) ^ n))) := by simp
      _ = toS (fromS (algebraMap k[X] R₂ p)) := by rw [hy]
      _ = algebraMap k[X] R₂ p := h2
      _ = y * algebraMap k[X] R₂ (((X : k[X]) * (X - 1)) ^ n) := hy.symm
  have hcomp2 : fromS.comp toS = AlgHom.id R₁ (AdjoinRoot Q) := by
    apply AdjoinRoot.algHom_ext
    change IsLocalization.Away.lift ((X : k[X]) * (X - 1)) hXX1_unit (toS (AdjoinRoot.root Q)) = AdjoinRoot.root Q
    have hto_root : toS (AdjoinRoot.root Q) = algebraMap k[X] R₂ X :=
      AdjoinRoot.liftAlgHom_root Q (Algebra.ofId R₁ R₂) (algebraMap k[X] R₂ X) hroot_R2
    rw [hto_root, IsLocalization.Away.lift_eq]
    simp [α]
  let eS : AdjoinRoot Q ≃ₐ[R₁] R₂ := AlgEquiv.ofAlgHom toS fromS hcomp1 hcomp2
  have hQ' : IsUnit (aeval α (derivative Q)) := by
    have hderiv : derivative Q = (derivative P).map (algebraMap k R₁) := by
      dsimp [Q]
      rw [derivative_sub, derivative_C, sub_zero, derivative_map]
    rw [hderiv, aeval_map_algebraMap]
    have hmap : eS (aeval α (derivative P)) = algebraMap k[X] R₂ (derivative P) := by
      change toS (aeval α (derivative P)) = _
      have : toS (fromS (algebraMap k[X] R₂ (derivative P))) = algebraMap k[X] R₂ (derivative P) :=
        AlgHom.congr_fun hcomp1 (algebraMap k[X] R₂ (derivative P))
      simpa [fromS, fromS_k] using this
    have h1 : IsUnit (eS.symm (eS (aeval α (derivative P)))) := by
      rw [hmap]
      exact hP_deriv_unit.map eS.symm
    simpa using h1
  exact etaleMul_of_adjoinRoot hμ R₁ R₂ Q hQ_monic d hQ_deg hQ' eS

lemma rel_P2 {k : Type u} [Field k] {A : Type v} [Ring A]
    (p : ℕ) (hp : p.Prime) [CharP k p]
    {μ : Assignment k A} (hμ : MeasureLaws μ) :
    μ (affineStructure k (Localization.Away ((X : k[X]) * (X - 1)))) =
      (p + 1) • μ (affineStructure k (Localization.Away (X : k[X]))) := by
  let R₂ := Localization.Away ((X : k[X]) * (X - 1))
  let P : k[X] := X ^ (p + 1) - X ^ p
  have hP_fact : P = X ^ p * (X - 1) := by dsimp [P]; ring
  have hP_monic : P.Monic := by
    dsimp [P]
    exact (monic_X_pow (p + 1)).sub_of_left (degree_lt_degree (by simp))
  have hP_deg : P.natDegree = p + 1 := by
    dsimp [P]
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
  have hX_unit : IsUnit (algebraMap k[X] R₂ (X : k[X])) := by
    have h := IsLocalization.Away.algebraMap_isUnit (S := R₂) ((X : k[X]) * (X - 1))
    rw [map_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have hX1_unit : IsUnit (algebraMap k[X] R₂ (X - 1 : k[X])) := by
    have h := IsLocalization.Away.algebraMap_isUnit (S := R₂) ((X : k[X]) * (X - 1))
    rw [map_mul] at h
    exact isUnit_of_mul_isUnit_right h
  have hP_unit : IsUnit (algebraMap k[X] R₂ P) := by
    rw [hP_fact, map_mul, map_pow]
    exact (hX_unit.pow p).mul hX1_unit
  have hP_deriv : derivative P = X ^ p := by
    dsimp [P]
    rw [derivative_sub, derivative_X_pow, derivative_X_pow]
    simp [Nat.cast_add]
  have hP_deriv_unit : IsUnit (algebraMap k[X] R₂ (derivative P)) := by
    rw [hP_deriv, map_pow]
    exact hX_unit.pow p
  have hP_X_dvd : (X : k[X]) ∣ P := by
    rw [hP_fact]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ hp.ne_zero) _
  have hP_X1_dvd : (X - 1 : k[X]) ∣ P := by
    rw [hP_fact]
    exact dvd_mul_left _ _
  exact rel_cover_R1_R2 hμ P (p + 1) hP_monic hP_deg (by omega)
    hP_unit hP_deriv_unit hP_X_dvd hP_X1_dvd

lemma rel_P4 {k : Type u} [Field k] {A : Type v} [Ring A]
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) [CharP k p]
    {μ : Assignment k A} (hμ : MeasureLaws μ) :
    μ (affineStructure k (Localization.Away ((X : k[X]) * (X - 1)))) =
      p • μ (affineStructure k (Localization.Away (X : k[X]))) := by
  let R₂ := Localization.Away ((X : k[X]) * (X - 1))
  let P : k[X] := X * (X - 1) ^ (p - 1)
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hX1_monic : (X - 1 : k[X]).Monic := monic_X_sub_C 1
  have hP_monic : P.Monic := monic_X.mul (hX1_monic.pow (p - 1))
  have hP_deg : P.natDegree = p := by
    dsimp [P]
    rw [natDegree_mul X_ne_zero (hX1_monic.pow (p - 1)).ne_zero, natDegree_X,
      hX1_monic.natDegree_pow, ← map_one C, natDegree_X_sub_C, mul_one]
    omega
  have hX_unit : IsUnit (algebraMap k[X] R₂ (X : k[X])) := by
    have h := IsLocalization.Away.algebraMap_isUnit (S := R₂) ((X : k[X]) * (X - 1))
    rw [map_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have hX1_unit : IsUnit (algebraMap k[X] R₂ (X - 1 : k[X])) := by
    have h := IsLocalization.Away.algebraMap_isUnit (S := R₂) ((X : k[X]) * (X - 1))
    rw [map_mul] at h
    exact isUnit_of_mul_isUnit_right h
  have hP_unit : IsUnit (algebraMap k[X] R₂ P) := by
    dsimp [P]
    rw [map_mul, map_pow]
    exact hX_unit.mul (hX1_unit.pow (p - 1))
  have hP_deriv : derivative P = -((X - 1) ^ (p - 2)) := by
    dsimp [P]
    rw [derivative_mul, derivative_X, one_mul, derivative_pow]
    have hdX1 : derivative (X - 1 : k[X]) = 1 := by simp
    rw [hdX1, mul_one]
    have hsplit : (X - 1 : k[X]) ^ (p - 1) = (X - 1) ^ (p - 2) * (X - 1) := by
      rw [← pow_succ]
      congr 1
      omega
    have hsub : p - 1 - 1 = p - 2 := by omega
    rw [hsplit, hsub]
    have hcast : ((p - 1 : ℕ) : k) = -1 := by
      have h1 : ((p - 1 : ℕ) : k) + ((1 : ℕ) : k) = (p : k) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
      rw [Nat.cast_one, CharP.cast_eq_zero k p] at h1
      exact eq_neg_of_add_eq_zero_left h1
    rw [hcast, map_neg, map_one]
    ring
  have hP_deriv_unit : IsUnit (algebraMap k[X] R₂ (derivative P)) := by
    rw [hP_deriv, map_neg, map_pow]
    exact (hX1_unit.pow (p - 2)).neg
  have hP_X_dvd : (X : k[X]) ∣ P := dvd_mul_right _ _
  have hP_X1_dvd : (X - 1 : k[X]) ∣ P :=
    dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  exact rel_cover_R1_R2 hμ P p hP_monic hP_deg (by omega)
    hP_unit hP_deriv_unit hP_X_dvd hP_X1_dvd

lemma mu_Gm_cut {k : Type u} [Field k] {A : Type v} [Ring A]
    {μ : Assignment k A} (hμ : MeasureLaws μ) :
    μ (affineStructure k (Localization.Away (X : k[X]))) =
      μ (𝟙 (Affine k)) + μ (affineStructure k (Localization.Away ((X : k[X]) * (X - 1)))) := by
  let R₁ := Localization.Away (X : k[X])
  let R₂ := Localization.Away ((X : k[X]) * (X - 1))
  let f : R₁ := algebraMap k[X] R₁ (X - 1)
  have hX1 : IsUnit (aeval (1 : k) (X : k[X])) := by simp
  let ev1 : R₁ →ₐ[k] k :=
    (IsLocalization.Away.liftAlgHom (X : k[X]) (f := (aeval (1 : k) : k[X] →ₐ[k] k)) hX1).restrictScalars k
  have hev1_surj : Function.Surjective ev1 := fun c => ⟨algebraMap k R₁ c, ev1.commutes c⟩
  have hev1_all : ∀ q : k[X], ev1 (algebraMap k[X] R₁ q) = q.eval 1 := by
    intro q
    change IsLocalization.Away.lift (X : k[X]) hX1 (algebraMap k[X] R₁ q) = q.eval 1
    rw [IsLocalization.Away.lift_eq]
    simp
  have hker : RingHom.ker ev1.toRingHom = Ideal.span {f} := by
    ext y
    obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, hy⟩ := IsLocalization.surj (Submonoid.powers (X : k[X])) y
    have hunit : IsUnit (algebraMap k[X] R₁ ((X : k[X]) ^ n)) := by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (X : k[X])).pow n
    obtain ⟨u, hu⟩ := hunit
    have hy_eq : y = algebraMap k[X] R₁ p * ↑u⁻¹ := by
      apply u.isUnit.mul_right_cancel
      rw [mul_assoc, Units.inv_mul, mul_one, hu]
      exact hy
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    rw [hy_eq, map_mul, mul_comm (algebraMap k[X] R₁ p)]
    have hinv : IsUnit (ev1 ↑u⁻¹) := u⁻¹.isUnit.map ev1
    rw [mul_eq_zero, or_iff_left hinv.ne_zero, Ideal.mem_span_singleton]
    have hmem : f ∣ ↑u⁻¹ * algebraMap k[X] R₁ p ↔ f ∣ algebraMap k[X] R₁ p := by
      constructor
      · rintro ⟨z, hz⟩
        refine ⟨↑u * z, ?_⟩
        calc algebraMap k[X] R₁ p
            = ↑u * (↑u⁻¹ * algebraMap k[X] R₁ p) := by
              rw [← mul_assoc, Units.mul_inv, one_mul]
          _ = ↑u * (f * z) := by rw [hz]
          _ = f * (↑u * z) := mul_left_comm _ _ _
      · rintro ⟨z, hz⟩
        refine ⟨↑u⁻¹ * z, ?_⟩
        rw [hz, mul_left_comm]
    rw [hmem, hev1_all p]
    constructor
    · intro hp0
      have hdvd : (X - 1 : k[X]) ∣ p := by
        simpa [IsRoot.def] using dvd_iff_isRoot.mpr hp0
      rcases hdvd with ⟨q, rfl⟩
      exact ⟨algebraMap k[X] R₁ q, by simp [f]⟩
    · rintro ⟨z, hz⟩
      have h0 := congr_arg ev1 hz
      have hf0 : ev1 f = 0 := by
        change ev1 (algebraMap k[X] R₁ (X - 1)) = 0
        rw [hev1_all]; simp
      rw [map_mul, hf0, zero_mul] at h0
      simpa [hev1_all p] using h0
  have hQ_equiv : (R₁ ⧸ Ideal.span {f}) ≃ₐ[k] k :=
    (Ideal.quotientEquivAlgOfEq k hker.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := ev1) hev1_surj)
  have hX_R2 : IsUnit (algebraMap k[X] R₂ (X : k[X])) := by
    have h := IsLocalization.Away.algebraMap_isUnit (S := R₂) ((X : k[X]) * (X - 1))
    rw [map_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have hX1_R2 : IsUnit (algebraMap k[X] R₂ (X - 1 : k[X])) := by
    have h := IsLocalization.Away.algebraMap_isUnit (S := R₂) ((X : k[X]) * (X - 1))
    rw [map_mul] at h
    exact isUnit_of_mul_isUnit_right h
  let g1 : R₁ →ₐ[k] R₂ :=
    (IsLocalization.Away.liftAlgHom (X : k[X]) (f := IsScalarTower.toAlgHom k k[X] R₂) hX_R2).restrictScalars k
  have hg1_f : IsUnit (g1 f) := by
    have : g1 f = algebraMap k[X] R₂ (X - 1) := by
      change IsLocalization.Away.lift (X : k[X]) hX_R2 (algebraMap k[X] R₁ (X - 1)) = _
      rw [IsLocalization.Away.lift_eq]
    rw [this]; exact hX1_R2
  let toR2 : Localization.Away f →ₐ[k] R₂ :=
    (IsLocalization.Away.liftAlgHom f (f := g1) hg1_f).restrictScalars k
  let baseL : k[X] →ₐ[k] Localization.Away f :=
    (IsScalarTower.toAlgHom k R₁ (Localization.Away f)).comp (IsScalarTower.toAlgHom k k[X] R₁)
  have hXX1_L : IsUnit (baseL ((X : k[X]) * (X - 1))) := by
    rw [map_mul]
    have h1 : IsUnit (baseL (X : k[X])) :=
      (IsLocalization.Away.algebraMap_isUnit (S := R₁) (X : k[X])).map (algebraMap R₁ (Localization.Away f))
    have h2 : IsUnit (baseL (X - 1 : k[X])) :=
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f
    exact h1.mul h2
  let fromR2 : R₂ →ₐ[k] Localization.Away f :=
    (IsLocalization.Away.liftAlgHom ((X : k[X]) * (X - 1)) (f := baseL) hXX1_L).restrictScalars k
  have hcomp1 : toR2.comp fromR2 = AlgHom.id k R₂ := by
    have hring : (toR2.comp fromR2).toRingHom = (AlgHom.id k R₂).toRingHom := by
      apply IsLocalization.ringHom_ext (Submonoid.powers ((X : k[X]) * (X - 1)))
      apply RingHom.ext; intro q
      change toR2 (IsLocalization.Away.lift ((X : k[X]) * (X - 1)) hXX1_L (algebraMap k[X] R₂ q)) = algebraMap k[X] R₂ q
      rw [IsLocalization.Away.lift_eq]
      change IsLocalization.Away.lift f hg1_f (algebraMap R₁ (Localization.Away f) (algebraMap k[X] R₁ q)) = _
      rw [IsLocalization.Away.lift_eq]
      change IsLocalization.Away.lift (X : k[X]) hX_R2 (algebraMap k[X] R₁ q) = _
      rw [IsLocalization.Away.lift_eq]
    exact AlgHom.coe_ringHom_injective hring
  have hcomp2 : fromR2.comp toR2 = AlgHom.id k (Localization.Away f) := by
    have hring : (fromR2.comp toR2).toRingHom = (AlgHom.id k (Localization.Away f)).toRingHom := by
      apply IsLocalization.ringHom_ext (Submonoid.powers f)
      apply IsLocalization.ringHom_ext (Submonoid.powers (X : k[X]))
      apply RingHom.ext; intro q
      change fromR2 (IsLocalization.Away.lift f hg1_f (algebraMap R₁ (Localization.Away f) (algebraMap k[X] R₁ q))) =
        algebraMap R₁ (Localization.Away f) (algebraMap k[X] R₁ q)
      rw [IsLocalization.Away.lift_eq]
      change fromR2 (IsLocalization.Away.lift (X : k[X]) hX_R2 (algebraMap k[X] R₁ q)) = _
      rw [IsLocalization.Away.lift_eq]
      change IsLocalization.Away.lift ((X : k[X]) * (X - 1)) hXX1_L (algebraMap k[X] R₂ q) = _
      rw [IsLocalization.Away.lift_eq]; rfl
    exact AlgHom.coe_ringHom_injective hring
  let hL_equiv : Localization.Away f ≃ₐ[k] R₂ := AlgEquiv.ofAlgHom toR2 fromR2 hcomp1 hcomp2
  have hR_var : Variety (affineStructure k R₁) := variety_affine R₁
  have hQ_var : Variety (affineStructure k (R₁ ⧸ Ideal.span {f})) := by
    have : IsReduced (R₁ ⧸ Ideal.span {f}) :=
      isReduced_of_injective hQ_equiv.toRingHom hQ_equiv.injective
    have : Algebra.FiniteType k (R₁ ⧸ Ideal.span {f}) :=
      Algebra.FiniteType.equiv inferInstance hQ_equiv.symm
    exact variety_affine _
  have hL_var : Variety (affineStructure k (Localization.Away f)) := by
    have : IsReduced (Localization.Away f) :=
      isReduced_of_injective hL_equiv.toRingHom hL_equiv.injective
    have : Algebra.FiniteType k (Localization.Away f) :=
      Algebra.FiniteType.equiv inferInstance hL_equiv.symm
    exact variety_affine _
  have hcut := mu_cut_principal hμ R₁ f hR_var hQ_var hL_var
  rw [mu_iso_of_algEquiv hμ hQ_equiv.symm, mu_iso_of_algEquiv hμ hL_equiv.symm,
    ← pt_eq_affineStructure] at hcut
  exact hcut

lemma mu_pt_eq_zero {k : Type u} [Field k] {A : Type v} [Ring A]
    (p : ℕ) (hp : p.Prime) [CharP k p]
    {μ : Assignment k A} (hμ : MeasureLaws μ) :
    μ (𝟙 (Affine k)) = 0 := by
  let a : A := μ (affineStructure k k[X])
  let e : A := μ (𝟙 (Affine k))
  let u1 : A := μ (affineStructure k (Localization.Away (X : k[X])))
  let u2 : A := μ (affineStructure k (Localization.Away ((X : k[X]) * (X - 1))))
  have hcut1 : a = e + u1 := mu_A1_cut hμ
  have hcut2 : u1 = e + u2 := mu_Gm_cut hμ
  have hAS : a = p • a := rel_artinSchreier p hp hμ
  have hP2 : u2 = (p + 1) • u1 := rel_P2 p hp hμ
  have hu1 : u1 = a - e := eq_sub_of_add_eq' hcut1.symm
  have hu2 : u2 = u1 - e := eq_sub_of_add_eq' hcut2.symm
  have hp_ge2 : 2 ≤ p := hp.two_le
  have ha_pm1 : (p - 1) • a = 0 := by
    have h1 : p • a = (p - 1) • a + a := by
      rw [← succ_nsmul, Nat.sub_add_cancel (by omega)]
    rw [h1] at hAS
    exact add_right_cancel (b := a) (by simpa using hAS.symm)
  have he_pm1 : (p - 1) • e = a := by
    have h1 : a - e - e = (p + 1) • (a - e) := by
      rw [← hu1, ← hu2, hP2]
    have h2 : (p + 1) • (a - e) = p • a + a - (p • e + e) := by
      rw [smul_sub, succ_nsmul, succ_nsmul]
    rw [h2, ← hAS] at h1
    have h3 : (p • e + e) - (e + e) = a := by
      have h4 : a - (e + e) = (a + a) - (p • e + e) := by
        simpa [sub_sub] using h1
      have h5 := congr_arg (fun z => z + (p • e + e)) h4
      rw [sub_add_cancel] at h5
      have h7 : a + (p • e + e) = a + a + (e + e) := by
        calc a + (p • e + e)
            = (a - (e + e) + (e + e)) + (p • e + e) := by rw [sub_add_cancel]
          _ = (a - (e + e) + (p • e + e)) + (e + e) := by abel
          _ = (a + a) + (e + e) := by rw [h5]
      have h8 : p • e + e = a + (e + e) := add_left_cancel (by rw [add_assoc] at h7; exact h7)
      exact sub_eq_of_eq_add h8
    have h4 : p • e + e = (p - 1) • e + (e + e) := by
      have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
      conv_lhs => rw [hp1, add_nsmul, one_nsmul]
      abel
    rw [h4, add_sub_cancel_right] at h3
    exact h3
  by_cases hp2 : p = 2
  · subst hp2
    have ha0 : a = 0 := by simpa using ha_pm1
    simpa [ha0] using he_pm1
  · have hP4 : u2 = p • u1 := rel_P4 p hp hp2 hμ
    have he_pm2 : (p - 2) • e = 0 := by
      have h1 : a - e - e = p • (a - e) := by
        rw [← hu1, ← hu2, hP4]
      rw [smul_sub, ← hAS] at h1
      have h2 : p • e = e + e := by
        have h3 : a - (e + e) = a - p • e := by simpa [sub_sub] using h1
        have h4 := congr_arg (fun z => z - a) h3
        have h5 : -(e + e) = -(p • e) := by
          have : a - (e + e) - a = -(e + e) := by abel
          have : a - p • e - a = -(p • e) := by abel
          simpa [‹a - (e + e) - a = -(e + e)›, ‹a - p • e - a = -(p • e)›] using h4
        exact (neg_inj.mp h5).symm
      have h3 : p • e = (p - 2) • e + (e + e) := by
        have hp2' : p = (p - 2) + 2 := (Nat.sub_add_cancel hp_ge2).symm
        conv_lhs => rw [hp2', add_nsmul, two_nsmul]
      rw [h3] at h2
      exact add_right_cancel (b := e + e) (by simpa using h2)
    have hea : e = a := by
      have hp1 : p - 1 = (p - 2) + 1 := by omega
      rw [hp1, add_nsmul, one_nsmul, he_pm2, zero_add] at he_pm1
      exact he_pm1
    rw [← hea] at ha_pm1
    have hp1 : p - 1 = (p - 2) + 1 := by omega
    rw [hp1, add_nsmul, one_nsmul, he_pm2, zero_add] at ha_pm1
    exact ha_pm1

end

end OMA.P_mo_485676

theorem OMA.solution : type_of% @OMA.S_mo_485676.main := by
  intro k _ A _ p hp _ μ hμ Y y hy
  rw [OMA.P_mo_485676.mu_mul_pt hμ y hy, OMA.P_mo_485676.mu_pt_eq_zero p hp hμ, mul_zero]
