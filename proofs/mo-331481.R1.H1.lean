import OMAReductions.R_mo_331481_R1

-- Credit: @bigdegenenergy

open CategoryTheory AlgebraicGeometry Limits Opposite Abelian Polynomial

private lemma rootCover {R : CommRingCat.{0}} (u : Rˣ) (m : ℕ) (hm : 0 < m)
    (hu : IsUnit (m : R)) :
    ∃ (S : CommRingCat.{0}) (a : R ⟶ S) (v : Sˣ),
      Etale (Spec.map a) ∧ Function.Surjective (Spec.map a) ∧ v ^ m = Units.map a.hom u := by
  let f : R[X] := X ^ m - C (u : R)
  have hf : f.Monic := monic_X_pow_sub_C _ hm.ne'
  let S := AdjoinRoot f
  let x : S := AdjoinRoot.root f
  have hx : x ^ m = algebraMap R S (u : R) := by
    apply sub_eq_zero.mp
    have h := (AdjoinRoot.aeval_eq (f := f) f).trans AdjoinRoot.mk_self
    change aeval x (X ^ m - C (u : R)) = 0 at h
    simpa only [map_sub, map_pow, aeval_X, aeval_C] using h
  have hxu : IsUnit x := (isUnit_pow_iff hm.ne').mp (hx ▸ u.isUnit.map (algebraMap R S))
  let P : StandardEtalePair R := ⟨f, hf, f.derivative, 1, 0, 1, by simp⟩
  have hg : IsUnit (AdjoinRoot.mk f P.g) := by
    rw [← AdjoinRoot.aeval_eq]
    simpa [P, f, derivative_X_pow, x] using
      (hu.map (algebraMap R S)).mul (hxu.pow (m - 1))
  letI : IsLocalization.Away (AdjoinRoot.mk f P.g) S :=
    IsLocalization.of_le_isUnit (Submonoid.powers_le.mpr hg)
  let e : P.Ring ≃ₐ[R] S := P.equivAwayAdjoinRoot.trans
    ((IsLocalization.algEquiv (.powers (AdjoinRoot.mk f P.g)) _ S).restrictScalars R)
  haveI : Algebra.Etale R S := Algebra.Etale.of_equiv e
  letI : Module.Finite R S := hf.finite_adjoinRoot
  let a : R ⟶ CommRingCat.of S := CommRingCat.ofHom (algebraMap R S)
  refine ⟨_, a, hxu.unit, ?_, ?_, ?_⟩
  · apply (HasRingHomProperty.Spec_iff (P := @Etale)).2
    change (algebraMap R S).Etale
    exact RingHom.etale_algebraMap.mpr inferInstance
  · change Function.Surjective (PrimeSpectrum.comap (algebraMap R S))
    haveI : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr (by
      rw [injective_iff_map_eq_zero]
      intro r hr
      by_contra h
      letI : Nontrivial R := ⟨⟨r, 0, h⟩⟩
      exact AdjoinRoot.mk_ne_zero_of_natDegree_lt hf (C_ne_zero.mpr h)
        (by simpa [f] using hm) hr)
    exact Algebra.IsIntegral.comap_surjective R S
  · apply Units.ext
    simpa [a] using hx

private noncomputable abbrev unitsPre (X : Scheme.{0}) :
    X.Etaleᵒᵖ ⥤ AddCommGrpCat.{1} :=
  (Scheme.Etale.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ ⋙
      forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙
      CommGrpCat.toAddCommGrp ⋙ AddCommGrpCat.uliftFunctor.{1, 0}

private lemma localRoot (W : Scheme.{0}) (m : ℕ) (hm : 0 < m)
    (hu : IsUnit (m : Γ(W, ⊤))) (u : Γ(W, ⊤)ˣ) (w : W) :
    ∃ (V : Scheme.{0}) (a : V ⟶ W), Etale a ∧ w ∈ Set.range a ∧
      ∃ v : Γ(V, ⊤)ˣ, v ^ m = Units.map a.appTop.hom u := by
  obtain ⟨i, y, hy⟩ := W.affineCover.exists_eq w
  let U := W.affineCover.X i
  let j : U ⟶ W := W.affineCover.f i
  let R := Γ(U, ⊤)
  let u' : Rˣ := Units.map j.appTop.hom u
  have hu' : IsUnit (m : R) := by
    rw [← map_natCast j.appTop.hom]
    exact hu.map j.appTop.hom
  obtain ⟨S, b, v, hb, hs, hv⟩ := rootCover u' m hm hu'
  let a : Spec S ⟶ W := Spec.map b ≫ U.isoSpec.inv ≫ j
  haveI : Etale (Spec.map b) := hb
  have ha : Etale a := by
    dsimp only [a, j]
    infer_instance
  refine ⟨_, a, ha, ?_, Units.map (Scheme.ΓSpecIso S).inv.hom v, ?_⟩
  · obtain ⟨z, hz⟩ := hs (U.isoSpec.hom y)
    refine ⟨z, ?_⟩
    have hh : U.isoSpec.inv (U.isoSpec.hom y) = y := by
      rw [← Scheme.Hom.comp_apply]
      simp
    simpa only [a, j, Scheme.Hom.comp_apply, hz, hh] using hy
  · have hΓ : a.appTop = j.appTop ≫ b ≫ (Scheme.ΓSpecIso S).inv := by
      simp only [a, Scheme.Hom.comp_appTop, Category.assoc]
      congr 1
      have hhom : U.isoSpec.hom.appTop = (Scheme.ΓSpecIso R).hom := by
        change U.toSpecΓ.appTop = _
        exact U.toSpecΓ_appTop
      have he : U.isoSpec.inv.appTop = (Scheme.ΓSpecIso R).inv := by
        have hcomp : U.isoSpec.inv.appTop ≫ U.isoSpec.hom.appTop = 𝟙 _ := by
          rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id]
          rfl
        rw [hhom] at hcomp
        apply (cancel_mono (Scheme.ΓSpecIso R).hom).mp
        rw [hcomp, Iso.inv_hom_id]
      rw [he]
      exact (Scheme.ΓSpecIso_inv_naturality b).symm
    rw [hΓ, ← map_pow, hv]
    rfl

set_option maxHeartbeats 1800000 in
private lemma units_epi {K : Type} [Field K] [CharZero K] (X : Scheme.{0})
    (f : X ⟶ Spec (CommRingCat.of K)) (m : ℕ) (hm : 0 < m) :
    Epi (m • 𝟙 (OMA.S_mo_331481.unitsSheaf X)) := by
  classical
  let F := unitsPre X
  let φ : F ⟶ F := m • 𝟙 F
  have hφ : Presheaf.IsLocallySurjective X.smallEtaleTopology φ := by
    constructor
    intro W s
    change ULift (Additive (Scheme.Γ.obj (op W.left))ˣ) at s
    have hu : IsUnit (m : Γ(W.left, ⊤)) := by
      let k : CommRingCat.of K ⟶ Γ(W.left, ⊤) :=
        (Scheme.ΓSpecIso (.of K)).inv ≫ (W.hom ≫ f).appTop
      rw [← map_natCast k.hom]
      exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hm.ne') : IsUnit (m : K)).map k.hom
    have h (w : W.left) := localRoot W.left m hm hu s.down.toMul w
    choose V a ha hw t ht using h
    letI (w : W.left) : Etale (a w) := ha w
    let Z (w : W.left) : X.Etale := Scheme.Etale.mk (a w ≫ W.hom)
    let g (w : W.left) : Z w ⟶ W := MorphismProperty.Over.homMk (a w) rfl
    refine X.smallEtaleTopology.superset_covering ?_
      (Scheme.ofArrows_mem_smallEtaleTopology_iff g |>.2 ?_)
    · apply (Sieve.generate_le_iff _ _).mpr
      rintro _ _ ⟨w⟩
      refine ⟨⟨Additive.ofMul (t w)⟩, ?_⟩
      change (m • 𝟙 F).app (op (Z w)) _ = F.map (g w).op s
      rw [NatTrans.app_nsmul, NatTrans.id_app]
      change ((m • (𝟙 (F.obj (op (Z w))))).hom) _ = _
      rw [AddCommGrpCat.hom_nsmul]
      change m • (⟨Additive.ofMul (t w)⟩ : ULift (Additive ((Scheme.Γ.obj (op (V w)))ˣ))) = _
      exact congrArg (fun z => ULift.up (Additive.ofMul z)) (ht w)
    · ext w
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨w, hw w⟩
  let L := presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{1}
  have hL : Sheaf.IsLocallySurjective (L.map φ) :=
    (Presheaf.isLocallySurjective_presheafToSheaf_map_iff _ φ).mpr hφ
  have hE : Epi (L.map φ) := (Sheaf.isLocallySurjective_iff_epi' _ _).mp hL
  change Epi (m • 𝟙 (L.obj F))
  rw [show m • 𝟙 (L.obj F) = L.map φ by
    change m • 𝟙 (L.obj F) = L.map (m • 𝟙 F)
    rw [Functor.map_nsmul, L.map_id F]]
  exact hE

private lemma card_exact {A B C D E : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D] [AddCommGroup E]
    (a : A →+ B) (b : B →+ C) (c : C →+ D) (d : D →+ E)
    (hab : Function.Exact a b) (hbc : Function.Exact b c) (hcd : Function.Exact c d) :
    Nat.card C = Nat.card (B ⧸ a.range) * Nat.card d.ker := by
  have h₁ : a.range = b.ker := AddSubgroup.ext fun x => (hab x).symm
  have h₂ : b.range = c.ker := AddSubgroup.ext fun x => (hbc x).symm
  have h₃ : c.range = d.ker := AddSubgroup.ext fun x => (hcd x).symm
  calc
    Nat.card C = Nat.card (C ⧸ c.ker) * Nat.card c.ker :=
      c.ker.card_eq_card_quotient_mul_card_addSubgroup
    _ = Nat.card (B ⧸ a.range) * Nat.card d.ker := by
      rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange c).toEquiv, h₃, ← h₂,
        ← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange b).toEquiv, ← h₁, mul_comm]

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem OMA.solution : OMA.R_mo_331481_R1.H1 := by
  intro K _ _ X f m hm
  letI : EssentiallySmall.{1} X.Etale := inferInstance
  letI : IsGrothendieckAbelian.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall X.smallEtaleTopology AddCommGrpCat.{1}
  letI : HasExt.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
    hasExt_of_enoughInjectives _
  dsimp only
  let F := OMA.S_mo_331481.unitsSheaf X
  let g : F ⟶ F := m • 𝟙 F
  haveI : Epi g := units_epi X f m hm
  let S := ShortComplex.kernelSequence g
  have hS : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact g)
    (show Mono (kernel.ι g) from inferInstance) (show Epi g from inferInstance)
  let T := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{1}).obj
    (AddCommGrpCat.of (ULift ℤ))
  have e₁ := (ShortComplex.ab_exact_iff_function_exact _).mp
    (Ext.covariant_sequence_exact₃' T hS 1 2 rfl)
  have e₂ := (ShortComplex.ab_exact_iff_function_exact _).mp
    (Ext.covariant_sequence_exact₁' T hS 1 2 rfl)
  have e₃ := (ShortComplex.ab_exact_iff_function_exact _).mp
    (Ext.covariant_sequence_exact₂' T hS 2)
  have h := card_exact _ _ _ _ e₁ e₂ e₃
  have hsmul (n : ℕ) : (Ext.mk₀ g).postcomp T (add_zero n) = m • AddMonoidHom.id (F.H n) := by
    ext x
    change x.comp (Ext.mk₀ (m • 𝟙 F)) (add_zero n) = m • x
    suffices ∀ k : ℕ, x.comp (Ext.mk₀ (k • 𝟙 F)) (add_zero n) = k • x from this m
    intro k
    induction k with
    | zero => simp only [zero_nsmul, Ext.mk₀_zero, Ext.comp_zero]
    | succ k ih =>
      rw [succ_nsmul, Ext.mk₀_add, Ext.comp_add, ih, Ext.comp_mk₀_id, succ_nsmul]
  change Nat.card (S.X₁.H 2) = _
  change Nat.card (S.X₁.H 2) = Nat.card (F.H 1 ⧸ ((Ext.mk₀ g).postcomp T (add_zero 1)).range) *
    Nat.card ((Ext.mk₀ g).postcomp T (add_zero 2)).ker at h
  rw [hsmul, hsmul] at h
  have hk : (m • AddMonoidHom.id (F.H 2)).ker = AddSubgroup.torsionBy (F.H 2) (m : ℤ) := by
    ext x
    change m • x = 0 ↔ (m : ℤ) • x = 0
    rw [natCast_zsmul]
  rw [hk] at h
  exact h
