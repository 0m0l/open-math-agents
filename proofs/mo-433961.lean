import OMAStatements.S_mo_433961

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_433961
open LinearMap TensorProduct Module IsLocalRing
open scoped TensorProduct

private lemma quasiProjective_locallyOfFiniteType {Y : Scheme} {f : Y ⟶ complexSpec}
    (hf : QuasiProjective f) : LocallyOfFiniteType f := by
  obtain ⟨n, i, hi, rfl⟩ := hf
  have : GradedRing (projectiveGrading n) := MvPolynomial.gradedAlgebra
  have hsurj : Function.Surjective (algebraMap ℂ (projectiveGrading n 0)) := by
    intro p
    obtain ⟨q, hq⟩ := p
    refine ⟨MvPolynomial.coeff 0 q, Subtype.ext ?_⟩
    exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (p := q)).mpr hq)).symm
  have : IsScalarTower ℂ (projectiveGrading n 0) (MvPolynomial (Fin (n + 1)) ℂ) :=
    IsScalarTower.of_algebraMap_eq (S := (projectiveGrading n 0 : Type)) fun _ => rfl
  have : Algebra.FiniteType (projectiveGrading n 0) (MvPolynomial (Fin (n + 1)) ℂ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ _ _
  have : LocallyOfFiniteType
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ (projectiveGrading n 0)))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.FiniteType.of_surjective _ hsurj)
  unfold projectiveSpaceMap
  infer_instance

private lemma coherent_finite_stalk {Y : Scheme} {F : Y.Modules} (h : Coherent F) (z : Y) :
    letI := stalkModule F z
    Module.Finite (Y.presheaf.stalk z) (Stalk F z) := by
  let := stalkModule F z
  classical
  obtain ⟨U, hz, n, a, ha⟩ := h.2 z
  let germs : Fin n → Stalk F z := fun j => F.presheaf.germ U z hz (a j)
  exact ⟨⟨Finset.univ.image germs, by simpa [germs] using ha z hz⟩⟩

private def idealMul {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    (I : Ideal R) : (I ⊗[R] N) →ₗ[R] N :=
  (TensorProduct.lid R N).toLinearMap.comp (I.subtype.rTensor N)

private lemma range_idealMul {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    (I : Ideal R) : LinearMap.range (idealMul (N := N) I) = I • ⊤ := by
  rw [idealMul, LinearMap.range_comp, Submodule.map_range_rTensor_subtype_lid]

private lemma idealMul_natural {R N P : Type*} [CommRing R] [AddCommGroup N]
    [Module R N] [AddCommGroup P] [Module R P] (I : Ideal R) (f : N →ₗ[R] P) :
    (idealMul I).comp (f.lTensor I) = f.comp (idealMul I) := by
  apply TensorProduct.ext'
  intro i n
  simp [idealMul]

/-- Flatness identifies the relations in the extended ideal with the ideal times the relations. -/
private lemma ker_le_ideal_smul_of_flat {R B F M : Type*}
    [CommRing R] [CommRing B] [Algebra R B]
    [AddCommGroup F] [Module B F] [Module R F] [IsScalarTower R B F]
    [AddCommGroup M] [Module B M] [Module R M] [IsScalarTower R B M]
    [Module.Flat R M] (I : Ideal R) (f : F →ₗ[B] M) (hf : Function.Surjective f)
    (hK : LinearMap.ker f ≤ I.map (algebraMap R B) • ⊤) :
    LinearMap.ker f ≤ I.map (algebraMap R B) • LinearMap.ker f := by
  let g := f.restrictScalars R
  intro x hx
  have htop : x ∈ I • (⊤ : Submodule R F) := by
    rw [← Submodule.restrictScalars_top R B, ← Ideal.smul_restrictScalars]
    exact hK hx
  rw [← range_idealMul] at htop
  obtain ⟨w, hw⟩ := htop
  -- Flatness makes ideal multiplication injective on the target.
  have hzero : g.lTensor I w = 0 := by
    have hinj : Function.Injective (idealMul (N := M) I) :=
      (TensorProduct.lid R M).injective.comp
        (Module.Flat.rTensor_preserves_injective_linearMap I.subtype Subtype.val_injective)
    apply hinj
    rw [← LinearMap.comp_apply, idealMul_natural, LinearMap.comp_apply, hw, map_zero]
    exact LinearMap.mem_ker.mp hx
  -- Right exactness lifts the resulting tensor to the kernel.
  obtain ⟨v, hv⟩ := (lTensor_exact I g.exact_subtype_ker_map hf w).mp hzero
  have hvx : (LinearMap.ker g).subtype (idealMul I v) = x := by
    rw [← LinearMap.comp_apply, ← idealMul_natural, LinearMap.comp_apply, hv, hw]
  have hmem : x ∈ I • (LinearMap.ker g) := by
    have hmap : (I • (⊤ : Submodule R (LinearMap.ker g))).map (LinearMap.ker g).subtype =
        I • LinearMap.ker g := by
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
    rw [← hvx, ← hmap]
    exact ⟨idealMul I v, by rw [← range_idealMul]; exact ⟨v, rfl⟩, rfl⟩
  change x ∈ ((I.map (algebraMap R B) • LinearMap.ker f).restrictScalars R)
  rw [Ideal.smul_restrictScalars]
  exact hmem

/-- Lift a basis modulo the extended maximal ideal and apply Nakayama twice. -/
private lemma free_of_free_fiber {R B M : Type*}
    [CommRing R] [IsLocalRing R] [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    [Algebra R B] [IsLocalHom (algebraMap R B)]
    [AddCommGroup M] [Module B M] [Module R M] [IsScalarTower R B M]
    [Module.Flat R M] [Module.Finite B M]
    (hfree : Module.Free (B ⧸ (maximalIdeal R).map (algebraMap R B))
      ((B ⧸ (maximalIdeal R).map (algebraMap R B)) ⊗[B] M)) : Module.Free B M := by
  classical
  let J := (maximalIdeal R).map (algebraMap R B)
  let D := B ⧸ J
  let q := TensorProduct.mk B D M 1
  have hJ : J ≤ maximalIdeal B := map_maximalIdeal_le (algebraMap R B)
  have hJac : J ≤ Ideal.jacobson (⊥ : Ideal B) := by
    rwa [jacobson_eq_maximalIdeal _ bot_ne_top]
  have : Nontrivial D :=
    Ideal.Quotient.nontrivial_iff.mpr (hJ.trans_lt (maximalIdeal.isMaximal B).lt_top).ne
  let b := Module.Free.chooseBasis D (D ⊗[B] M)
  have hq : Function.Surjective q :=
    TensorProduct.mk_surjective B M D Ideal.Quotient.mk_surjective
  choose v hv using fun i => hq (b i)
  let ι := Module.Free.ChooseBasisIndex D (D ⊗[B] M)
  have : Finite ι := Module.Finite.finite_basis b
  let f := Finsupp.linearCombination B v
  let e := (Finsupp.basisSingleOne (R := B) (ι := ι)).baseChange D
  -- The lifted map becomes an isomorphism modulo the extended ideal.
  have hbase : f.baseChange D = (e.equiv b (Equiv.refl _)).toLinearMap := by
    apply e.ext
    intro i
    change f.baseChange D (e i) = e.equiv b (Equiv.refl ι) (e i)
    rw [Basis.equiv_apply]
    simpa [e, f, q] using hv i
  let qF := TensorProduct.mk B D (ι →₀ B) 1
  have hqF : Function.Surjective qF :=
    TensorProduct.mk_surjective B _ D Ideal.Quotient.mk_surjective
  have hcomm (x : ι →₀ B) :
      q (f x) = f.baseChange D (qF x) := by
    simp [q, qF]
  have hmap : (LinearMap.range f).map q = ⊤ := by
    rw [← LinearMap.range_comp, LinearMap.range_eq_top]
    intro y
    obtain ⟨x, hx⟩ := (e.equiv b (Equiv.refl _)).surjective y
    obtain ⟨u, rfl⟩ := hqF x
    exact ⟨u, by rw [LinearMap.comp_apply, hcomm, hbase]; exact hx⟩
  -- Nakayama gives surjectivity from surjectivity modulo the ideal.
  have hf : Function.Surjective f := by
    rw [← LinearMap.range_eq_top]
    have hsup : LinearMap.range f ⊔ J • ⊤ = ⊤ := by
      rw [← LinearMap.ker_tensorProductMk, ← Submodule.comap_map_eq, hmap, Submodule.comap_top]
    exact top_unique <| Submodule.le_of_le_smul_of_le_jacobson_bot
      Module.Finite.fg_top hJac (le_of_eq hsup.symm)
  -- The kernel lies in the ideal times the source, by injectivity modulo the ideal.
  have hker : LinearMap.ker f ≤ J • ⊤ := by
    intro x hx
    rw [← LinearMap.ker_tensorProductMk]
    change qF x = 0
    have hinj : Function.Injective (f.baseChange D) := by
      rw [hbase]
      exact (e.equiv b (Equiv.refl _)).injective
    apply hinj
    rw [← hcomm, LinearMap.mem_ker.mp hx, map_zero, map_zero]
  have hker' : LinearMap.ker f ≤ J • LinearMap.ker f :=
    ker_le_ideal_smul_of_flat (maximalIdeal R) f hf hker
  have hzero : LinearMap.ker f = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot J _ (IsNoetherian.noetherian _) hker' hJac
  let E := LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp hzero, hf⟩
  exact Module.Free.of_basis (Finsupp.basisSingleOne.map E)

theorem OMA.solution : type_of% @OMA.S_mo_433961.main := by
  intro X S f g _ _ hf hg F hcoh hflat z _ _ hfree
  let Z : Scheme := pullback f g
  let π : Z ⟶ S := pullback.snd f g
  let R := S.presheaf.stalk (π z)
  let B := Z.presheaf.stalk z
  let M := Stalk F z
  let := stalkModule F z
  let : Algebra R B := (π.stalkMap z).hom.toAlgebra
  have : IsLocalHom (algebraMap R B) := by
    change IsLocalHom (π.stalkMap z).hom
    infer_instance
  let : Module R M := Module.compHom M (algebraMap R B)
  have : IsScalarTower R B M := IsScalarTower.of_compHom R B M
  have : Module.Flat R M := hflat z
  have : Module.Finite B M := coherent_finite_stalk hcoh z
  have : LocallyOfFiniteType f := quasiProjective_locallyOfFiniteType hf
  have : LocallyOfFiniteType g := quasiProjective_locallyOfFiniteType hg
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian g
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian π
  have : IsNoetherianRing B := inferInstanceAs (IsNoetherianRing (Z.presheaf.stalk z))
  exact free_of_free_fiber (R := R) (B := B) (M := M) hfree
