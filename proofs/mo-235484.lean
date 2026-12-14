import OMAStatements.S_mo_235484

open AlgebraicGeometry CategoryTheory Limits
universe u
namespace OMA
section
variable (k : Type u) [Field k]

abbrev pg := MvPolynomial.homogeneousSubmodule (Fin 2) k
noncomputable instance pgGraded : GradedAlgebra (pg k) := MvPolynomial.gradedAlgebra
noncomputable instance pgAlg : Algebra k ↥(pg k 0) := SetLike.GradeZero.instAlgebra _
noncomputable abbrev P := Proj (pg k)

lemma projProp : IsProper (Proj.toSpecZero (pg k)) := by
  have : IsScalarTower k ↥(pg k 0) (MvPolynomial (Fin 2) k) :=
    IsScalarTower.of_algebraMap_eq (R := k) (S := ↥(pg k 0)) (A := MvPolynomial (Fin 2) k) fun _ => rfl
  have : Algebra.FiniteType ↥(pg k 0) (MvPolynomial (Fin 2) k) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  infer_instance

noncomputable def pgen : ProjectiveSpectrum (pg k) where
  asHomogeneousIdeal := ⊥
  isPrime := Ideal.isPrime_bot
  not_irrelevant_le := by
    intro h
    have hx := h (HomogeneousIdeal.mem_irrelevant_of_mem (pg k) (show 0 < (1 : ℕ) by omega)
      (MvPolynomial.isHomogeneous_X k (0 : Fin 2)))
    have h0 : MvPolynomial.X (R := k) (0 : Fin 2) ∈ (⊥ : Ideal (MvPolynomial (Fin 2) k)) := hx
    exact MvPolynomial.X_ne_zero (0 : Fin 2) (Ideal.mem_bot.mp h0)

lemma pgen_generic : IsGenericPoint (pgen k) (Set.univ : Set (ProjectiveSpectrum (pg k))) := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨s, hs⟩ := (ProjectiveSpectrum.isClosed_iff_zeroLocus (pg k) _).mp
    (isClosed_closure (s := {(pgen k)}))
  have hm : pgen k ∈ ProjectiveSpectrum.zeroLocus (pg k) s := hs ▸ subset_closure (Set.mem_singleton _)
  rw [hs]
  intro a ha
  have h0 : a ∈ (⊥ : Ideal (MvPolynomial (Fin 2) k)) := hm ha
  rw [Ideal.mem_bot.mp h0]
  exact Ideal.zero_mem _

lemma projStalkDomain (x : P k) : IsDomain ↥((P k).presheaf.stalk x) := by
  letI := x.isPrime
  let φ := algebraMap (HomogeneousLocalization.AtPrime (pg k) x.asHomogeneousIdeal.toIdeal)
    (Localization x.asHomogeneousIdeal.toIdeal.primeCompl)
  have hφ : Function.Injective φ := HomogeneousLocalization.val_injective (𝒜 := pg k) _
  have : IsDomain (HomogeneousLocalization.AtPrime (pg k) x.asHomogeneousIdeal.toIdeal) :=
    Function.Injective.isDomain φ hφ
  let e := (Proj.stalkIso (pg k) x).commRingCatIsoToRingEquiv
  exact Function.Injective.isDomain e.toRingHom e.injective

lemma projInt : IsIntegral (P k) := by
  have : IrreducibleSpace (P k) := (irreducibleSpace_def _).mpr (pgen_generic k).isIrreducible
  have (x : P k) : _root_.IsReduced ↥((P k).presheaf.stalk x) := by
    have := projStalkDomain k x
    infer_instance
  have := isReduced_of_isReduced_stalk (P k)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

noncomputable def pp : P k ⟶ Spec (CommRingCat.of k) := (OMA.S_mo_235484.projectiveSpaceOver k 1).hom

lemma ppProp : IsProper (pp k) := by
  have := projProp k
  have h : Function.Bijective (algebraMap k ↥(pg k 0)) := by
    constructor
    · intro a b hab
      exact MvPolynomial.C_injective (Fin 2) k (congrArg Subtype.val hab)
    · intro x
      obtain ⟨c, hc⟩ : ∃ c : k, algebraMap k (MvPolynomial (Fin 2) k) c = x.val := by
        have hx : x.val ∈ pg k 0 := x.property
        simpa only [pg, MvPolynomial.homogeneousSubmodule_zero, Submodule.mem_one] using hx
      exact ⟨c, Subtype.ext hc⟩
  let e := RingEquiv.ofBijective (algebraMap k ↥(pg k 0)) h
  have : IsIso (CommRingCat.ofHom (algebraMap k ↥(pg k 0))) :=
    show IsIso e.toCommRingCatIso.hom by infer_instance
  change IsProper (Proj.toSpecZero (pg k) ≫ Spec.map (CommRingCat.ofHom (algebraMap k ↥(pg k 0))))
  infer_instance

noncomputable def pother : ProjectiveSpectrum (pg k) := by
  classical
  let x := MvPolynomial.X (R := k) (0 : Fin 2)
  refine ⟨⟨Ideal.span {x}, Ideal.homogeneous_span _ _ ?_⟩, ?_, ?_⟩
  · intro a ha
    rw [Set.mem_singleton_iff.mp ha]
    exact ⟨1, MvPolynomial.isHomogeneous_X k _⟩
  · exact (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero (0 : Fin 2))).mpr MvPolynomial.X_prime
  · intro h
    have h' : MvPolynomial.X (R := k) (1 : Fin 2) ∈ Ideal.span {x} :=
      h (HomogeneousIdeal.mem_irrelevant_of_mem (pg k) Nat.zero_lt_one (MvPolynomial.isHomogeneous_X k _))
    let e := MvPolynomial.eval (R := k) (fun i : Fin 2 => if i = 0 then 0 else 1)
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp h'
    have hh := congrArg e hz
    simp [e, x] at hh

lemma pother_ne : pother k ≠ pgen k := by
  intro h
  have hx : MvPolynomial.X (R := k) (0 : Fin 2) ∈ (pother k).asHomogeneousIdeal :=
    Ideal.subset_span (Set.mem_singleton _)
  rw [h] at hx
  exact MvPolynomial.X_ne_zero (0 : Fin 2) (Ideal.mem_bot.mp hx)

lemma projPos : 0 < topologicalKrullDim (P k) := by
  let a : TopologicalSpace.IrreducibleCloseds (P k) := ⟨closure {(pother k)}, isIrreducible_singleton.closure, isClosed_closure⟩
  let b : TopologicalSpace.IrreducibleCloseds (P k) := ⟨Set.univ, (pgen_generic k).isIrreducible, isClosed_univ⟩
  apply Order.krullDim_pos_iff.mpr
  have hab : a ≤ b := show (a : Set (P k)) ⊆ (b : Set (P k)) from Set.subset_univ _
  refine ⟨a, b, lt_of_le_of_ne hab ?_⟩
  intro h
  have hg : IsGenericPoint (pother k : P k) (Set.univ : Set (P k)) := congrArg (fun c : TopologicalSpace.IrreducibleCloseds (P k) => (c : Set (P k))) h
  have : T0Space (ProjectiveSpectrum (pg k)) := (inferInstance : T0Space ↥(P k))
  exact pother_ne k (hg.eq (pgen_generic k))

lemma projBound : topologicalKrullDim (P k) < ⊤ := by
  let f : ProjectiveSpectrum (pg k) → PrimeSpectrum (MvPolynomial (Fin 2) k) := fun x => ⟨x.asHomogeneousIdeal.toIdeal, x.isPrime⟩
  have hf : Topology.IsInducing f := by
    constructor
    apply TopologicalSpace.ext
    funext s
    apply propext
    change IsOpen s ↔ ∃ t, IsOpen t ∧ f ⁻¹' t = s
    rw [ProjectiveSpectrum.isOpen_iff]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨(PrimeSpectrum.zeroLocus a)ᶜ, (PrimeSpectrum.isClosed_zeroLocus a).isOpen_compl, ?_⟩
      have hb : f ⁻¹' PrimeSpectrum.zeroLocus a = sᶜ := ha.symm
      rw [Set.preimage_compl, hb, compl_compl]
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨a, ha⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).mp ht.isClosed_compl
      exact ⟨a, by rw [← Set.preimage_compl, ha]; rfl⟩
  refine lt_of_le_of_lt hf.topologicalKrullDim_le ?_
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, MvPolynomial.ringKrullDim_of_isNoetherianRing]
  simp
  change ((2 : ENat) : WithBot ENat) < ((⊤ : ENat) : WithBot ENat)
  exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top 2)

lemma projDim : ∃ d : ℕ, 0 < d ∧ topologicalKrullDim (P k) = (↑(d : ENat) : WithBot ENat) := by
  have hp := projPos k
  have hb := projBound k
  generalize h : topologicalKrullDim (P k) = n at hp hb ⊢
  induction n using WithBot.recBotCoe with
  | bot => exact (not_lt_bot hp).elim
  | coe m =>
    induction m using ENat.recTopCoe with
    | top => exact (lt_irrefl _ hb).elim
    | coe d =>
      refine ⟨d, ?_, rfl⟩
      exact_mod_cast hp

end

lemma genFlat {Y : Scheme.{u}} [IsIntegral Y] : Flat (Y.fromSpecResidueField (genericPoint Y)) := by
  apply Flat.of_stalkMap
  intro x
  apply RingHom.Flat.of_isField
  rw [Y.fromSpecResidueField_apply]
  exact Field.toIsField ↥Y.functionField

lemma fieldTrans {k R : Type u} [Field k] [CommRing R] (c : R ≃+* k) : IsField R := by
  refine ⟨?_, mul_comm, ?_⟩
  · exact ⟨0, 1, fun h => (zero_ne_one (α := k)) (by simpa using congrArg c h)⟩
  · intro a ha
    refine ⟨c.symm ((c a)⁻¹), c.injective ?_⟩
    have hh : c a ≠ 0 := fun h => ha (c.injective (h.trans c.map_zero.symm))
    simp [hh]

lemma flatOverField {k : Type u} [Field k] {T : Scheme.{u}} (p : T ⟶ Spec (CommRingCat.of k)) : Flat p := by
  apply Flat.of_stalkMap
  intro x
  apply RingHom.Flat.of_isField
  let y : PrimeSpectrum k := p x
  let e := (Spec.stalkIso (CommRingCat.of k) y).commRingCatIsoToRingEquiv
  let d : k ≃ₐ[k] Localization.AtPrime y.asIdeal := IsLocalization.atUnits k y.asIdeal.primeCompl (by
    intro a ha
    exact isUnit_iff_ne_zero.mpr (fun he => (Ideal.mem_primeCompl_iff.mp ha) (he ▸ y.asIdeal.zero_mem)))
  exact fieldTrans (e.trans d.toRingEquiv.symm)

lemma localFlat {X Y U : Scheme.{u}} (f : X ⟶ Y) (i : U ⟶ X) [IsOpenImmersion i] [Flat (i ≫ f)]
    (x : U) : (f.stalkMap (i x)).hom.Flat := by
  have h := Flat.stalkMap (i ≫ f) x
  rw [Scheme.Hom.stalkMap_comp] at h
  have hf : (inv (i.stalkMap x)).hom.Flat := by
    apply RingHom.Flat.of_bijective
    exact (asIso (inv (i.stalkMap x))).commRingCatIsoToRingEquiv.bijective
  have hh := h.comp hf
  change (((f.stalkMap (i x) ≫ i.stalkMap x) ≫ inv (i.stalkMap x)).hom).Flat at hh
  rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at hh
  exact hh

lemma copFlat {A B Y : Scheme.{u}} (a : A ⟶ Y) (b : B ⟶ Y) [Flat a] [Flat b] : Flat (coprod.desc a b) := by
  apply Flat.of_stalkMap
  intro x
  obtain ⟨s, rfl⟩ := (coprodMk A B).surjective x
  cases s with
  | inl z =>
    rw [coprodMk_inl]
    have : Flat ((coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc a b) := by simpa only [coprod.inl_desc]
    exact localFlat _ coprod.inl z
  | inr z =>
    rw [coprodMk_inr]
    have : Flat ((coprod.inr : B ⟶ A ⨿ B) ≫ coprod.desc a b) := by simpa only [coprod.inr_desc]
    exact localFlat _ coprod.inr z

lemma copRed {A B : Scheme.{u}} [Nonempty A] [Nonempty B] : ¬ IrreducibleSpace ↥(A ⨿ B) := by
  intro h
  let j : A ⟶ A ⨿ B := coprod.inl
  let l : B ⟶ A ⨿ B := coprod.inr
  have h1 : IsOpen (Set.range j) := j.isOpenEmbedding.isOpen_range
  have h2 : IsOpen (Set.range l) := l.isOpenEmbedding.isOpen_range
  obtain ⟨z, hz⟩ := nonempty_preirreducible_inter h1 h2 (Set.range_nonempty j) (Set.range_nonempty l)
  exact Set.disjoint_left.mp (isCompl_range_inl_inr A B).disjoint hz.1 hz.2

lemma copFiber_range {A B Y : Scheme.{u}} (a : A ⟶ Y) (b : B ⟶ Y)
    (y : Y) (hy : ∀ x : B, b x ≠ y) :
    Set.range ((coprod.desc a b).fiberι y) ⊆ Set.range (coprod.inl : A ⟶ A ⨿ B) := by
  rw [Scheme.Hom.range_fiberι]
  intro x hx
  obtain ⟨s, rfl⟩ := (coprodMk A B).surjective x
  cases s with
  | inl z => exact ⟨z, (coprodMk_inl A B z).symm⟩
  | inr z =>
    rw [coprodMk_inr] at hx
    have hh : (coprod.desc a b) ((coprod.inr : B ⟶ A ⨿ B) z) = y := hx
    rw [← Scheme.Hom.comp_apply, coprod.inr_desc] at hh
    exact (hy z hh).elim

lemma copFiberPB {A B Y : Scheme.{u}} (a : A ⟶ Y) (b : B ⟶ Y)
    (y : Y) (hy : ∀ x : B, b x ≠ y) :
    IsPullback (IsOpenImmersion.lift coprod.inl ((coprod.desc a b).fiberι y) (copFiber_range a b y hy))
      ((coprod.desc a b).fiberToSpecResidueField y) a (Y.fromSpecResidueField y) := by
  let f := coprod.desc a b
  let r := Y.fromSpecResidueField y
  let i : A ⟶ A ⨿ B := coprod.inl
  let l : f.fiber y ⟶ A := IsOpenImmersion.lift i (f.fiberι y) (copFiber_range a b y hy)
  have hl : l ≫ i = f.fiberι y := IsOpenImmersion.lift_fac _ _ _
  have hif : i ≫ f = a := coprod.inl_desc a b
  have h : l ≫ a = f.fiberToSpecResidueField y ≫ r := by
    rw [← f.fiber_fac, ← hl, Category.assoc, hif]
  change IsPullback l (f.fiberToSpecResidueField y) a r
  have H : IsPullback (f.fiberι y) (f.fiberToSpecResidueField y) f r := IsPullback.of_hasPullback f r
  refine IsPullback.of_isLimit' ⟨h⟩ ?_
  refine PullbackCone.IsLimit.mk _ (fun s => H.lift (s.fst ≫ i) s.snd (by rw [Category.assoc, hif, s.condition])) ?_ ?_ ?_
  · intro s
    apply (cancel_mono i).mp
    rw [Category.assoc, hl, IsPullback.lift_fst]
  · intro s
    apply IsPullback.lift_snd
  · intro s m h₁ h₂
    apply H.hom_ext
    · rw [IsPullback.lift_fst, ← hl, ← Category.assoc]
      exact congrArg (fun t => t ≫ i) h₁
    · rw [IsPullback.lift_snd]
      exact h₂

noncomputable def copFiberIso {A B Y : Scheme.{u}} (a : A ⟶ Y) (b : B ⟶ Y)
    (y : Y) (hy : ∀ x : B, b x ≠ y) : a.fiber y ≅ (coprod.desc a b).fiber y :=
  (copFiberPB a b y hy).isoPullback.symm

lemma copFiberIso_comm {A B Y : Scheme.{u}} (a : A ⟶ Y) (b : B ⟶ Y)
    (y : Y) (hy : ∀ x : B, b x ≠ y) :
    (copFiberIso a b y hy).hom ≫ (coprod.desc a b).fiberToSpecResidueField y = a.fiberToSpecResidueField y := by
  exact (copFiberPB a b y hy).isoPullback_inv_snd

lemma prodFiberPB {T Y S : Scheme.{u}} (p : T ⟶ S) (q : Y ⟶ S) (y : Y) :
    IsPullback ((pullback.snd p q).fiberι y ≫ pullback.fst p q)
      ((pullback.snd p q).fiberToSpecResidueField y) p (Y.fromSpecResidueField y ≫ q) := by
  have h : IsPullback ((pullback.snd p q).fiberι y) ((pullback.snd p q).fiberToSpecResidueField y)
      (pullback.snd p q) (Y.fromSpecResidueField y) := IsPullback.of_hasPullback _ _
  exact h.paste_horiz (IsPullback.of_hasPullback p q)

noncomputable def prodFiberIso {T Y S : Scheme.{u}} (p : T ⟶ S) (q : Y ⟶ S) (y : Y)
    [IsIso (Y.fromSpecResidueField y ≫ q)] : T ≅ (pullback.snd p q).fiber y := by
  have := (prodFiberPB p q y).isIso_fst_of_isIso
  exact (asIso ((pullback.snd p q).fiberι y ≫ pullback.fst p q)).symm

lemma prodFiberIso_comm {T Y S : Scheme.{u}} (p : T ⟶ S) (q : Y ⟶ S) (y : Y)
    [IsIso (Y.fromSpecResidueField y ≫ q)] :
    (prodFiberIso p q y).hom ≫ (pullback.snd p q).fiberToSpecResidueField y ≫ Y.fromSpecResidueField y ≫ q = p := by
  have := (prodFiberPB p q y).isIso_fst_of_isIso
  rw [← (prodFiberPB p q y).w, ← Category.assoc]
  change (inv ((pullback.snd p q).fiberι y ≫ pullback.fst p q) ≫
    ((pullback.snd p q).fiberι y ≫ pullback.fst p q)) ≫ p = p
  rw [IsIso.inv_hom_id, Category.id_comp]

lemma closedRes {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType q] (y : Y) (hy : IsClosed ({y} : Set Y)) :
    IsIso (Y.fromSpecResidueField y ≫ q) := by
  rw [← SpecMap_residueFieldIsoBase_inv q y hy]
  infer_instance

lemma identityImmersion (Y : Scheme.{u}) : IsImmersion (𝟙 Y) := by
  have : IsOpenImmersion (𝟙 Y) := inferInstance
  exact IsImmersion.instOfIsOpenImmersion _
end OMA

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_235484.main := by
  intro k _ _
  let Y := OMA.P k
  let p := OMA.pp k
  have hY : IsIntegral Y := OMA.projInt k
  have hp : IsProper p := OMA.ppProp k
  obtain ⟨d, hd, hdim⟩ := OMA.projDim k
  let η := genericPoint Y
  let a := pullback.snd p p
  let b := Y.fromSpecResidueField η
  let f := coprod.desc a b
  have : Flat p := OMA.flatOverField p
  have : Flat a := by dsimp [a]; infer_instance
  have : Flat b := OMA.genFlat
  refine ⟨d, Y, p, _, f, hd, hY, ?_, OMA.copFlat a b, ?_, ?_⟩
  · exact ⟨1, 𝟙 Y, OMA.identityImmersion Y, Category.id_comp p⟩
  · intro y hy
    have hn : η ≠ y := by
      intro h
      have hη : IsClosed ({η} : Set Y) := h.symm ▸ hy
      have hc : closure ({η} : Set Y) = Set.univ := genericPoint_spec Y
      rw [hη.closure_eq] at hc
      have hh (z : Y) : z = η := Set.mem_singleton_iff.mp (hc.symm ▸ Set.mem_univ z)
      exact OMA.pother_ne k ((hh (OMA.pother k)).trans (hh (OMA.pgen k)).symm)
    have hby (x : Spec (Y.residueField η)) : b x ≠ y := by
      simpa only [b, Scheme.fromSpecResidueField_apply] using hn
    have : IsIso (Y.fromSpecResidueField y ≫ p) := OMA.closedRes p y hy
    let e₁ : Y ≅ a.fiber y := OMA.prodFiberIso p p y
    let e₂ : a.fiber y ≅ f.fiber y := OMA.copFiberIso a b y hby
    let e := e₁ ≪≫ e₂
    let g := f.fiberToSpecResidueField y ≫ Y.fromSpecResidueField y ≫ p
    have hg : e.hom ≫ g = p := by
      change (e₁.hom ≫ e₂.hom) ≫ f.fiberToSpecResidueField y ≫ Y.fromSpecResidueField y ≫ p = p
      rw [Category.assoc, ← Category.assoc e₂.hom, OMA.copFiberIso_comm]
      exact OMA.prodFiberIso_comm p p y
    refine ⟨?_, IsIntegral.of_isIso e.hom, ?_⟩
    · change IsProper g
      have he : g = e.inv ≫ p := calc
        g = e.inv ≫ e.hom ≫ g := (Iso.inv_hom_id_assoc e g).symm
        _ = e.inv ≫ p := congrArg (fun q => e.inv ≫ q) hg
      rw [he]
      infer_instance
    · have h₁ := e.hom.homeomorph.isEmbedding.isInducing.topologicalKrullDim_le
      have h₂ := e.inv.homeomorph.isEmbedding.isInducing.topologicalKrullDim_le
      exact (le_antisymm h₂ h₁).trans hdim
  · have : Nonempty ↥(pullback p p) := ⟨(pullback.lift (𝟙 Y) (𝟙 Y) rfl) (OMA.pgen k)⟩
    have : Nonempty ↥(Spec (Y.residueField η)) := ⟨IsLocalRing.closedPoint ↥(Y.residueField η)⟩
    exact OMA.copRed
