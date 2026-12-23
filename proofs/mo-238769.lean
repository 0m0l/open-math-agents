import OMAStatements.S_mo_238769
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc

namespace OMA.P_mo_238769

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace OMA.S_mo_238769

noncomputable section

/-- A ring-theoretic equivalence relation preserved by all ring homomorphisms, used to construct
the Zariski-sheafified moduli functors for both counterexamples. -/
private structure RingQuotSys where
  rel : ∀ (T : Type), [CommRing T] → T → T → Prop
  iseqv : ∀ (T : Type) [CommRing T], Equivalence (rel T)
  map_rel : ∀ {T₁ T₂ : Type} [CommRing T₁] [CommRing T₂] (φ : T₁ →+* T₂)
    {x y : T₁}, rel T₁ x y → rel T₂ (φ x) (φ y)

private def QSetoid (Q : RingQuotSys) (T : Type) [CommRing T] : Setoid T where
  r := Q.rel T
  iseqv := Q.iseqv T

private abbrev QType (Q : RingQuotSys) (T : Type) [CommRing T] : Type :=
  Quotient (QSetoid Q T)

private def QMap (Q : RingQuotSys) {T₁ T₂ : Type} [CommRing T₁] [CommRing T₂] (φ : T₁ →+* T₂) :
    QType Q T₁ → QType Q T₂ :=
  Quotient.map' φ fun _ _ h => Q.map_rel φ h

/-- The Zariski sheaf of sections of `(O_S / Q)` on `Sch / k`. -/
private def sheafQuotFunctor (k : Type) [Field k] (Q : RingQuotSys) :
    (SchemeOver k)ᵒᵖ ⥤ Type where
  obj S :=
    { σ : ∀ x : S.unop.left, QType Q (S.unop.left.presheaf.stalk x) //
      ∀ x : S.unop.left,
        ∃ (U : S.unop.left.Opens) (_ : x ∈ U) (s : Γ(S.unop.left, U)),
          ∀ y (hy : y ∈ U),
            σ y = Quotient.mk (QSetoid Q _) (S.unop.left.presheaf.germ U y hy s) }
  map {S₁ S₂} f := TypeCat.ofHom fun σ =>
    ⟨fun x => QMap Q (f.unop.left.stalkMap x).hom (σ.1 (f.unop.left x)), by
      intro x
      obtain ⟨U, hxU, s, hs⟩ := σ.2 (f.unop.left x)
      refine ⟨f.unop.left ⁻¹ᵁ U, hxU, f.unop.left.app U s, fun y hy => ?_⟩
      dsimp only
      rw [hs (f.unop.left y) hy]
      change Quotient.mk (QSetoid Q _)
          ((Scheme.Hom.stalkMap (Over.Hom.left f.unop) y).hom
            ((S₁.unop.left.presheaf.germ U (f.unop.left y) hy).hom s)) =
        Quotient.mk (QSetoid Q _)
          ((S₂.unop.left.presheaf.germ (f.unop.left ⁻¹ᵁ U) y hy).hom
            ((Scheme.Hom.app (Over.Hom.left f.unop) U).hom s))
      congr 1
      exact congrArg (fun h : Γ(S₁.unop.left, U) ⟶ S₂.unop.left.presheaf.stalk y => h.hom s)
        (Scheme.Hom.germ_stalkMap f.unop.left U y hy)⟩
  map_id S := by
    apply ConcreteCategory.hom_ext
    intro σ
    ext x
    dsimp [QMap]
    refine Quotient.inductionOn' (σ.1 x) fun a => ?_
    change Quotient.mk (QSetoid Q _) ((Scheme.Hom.stalkMap (𝟙 S.unop.left) x).hom a) = _
    rw [Scheme.Hom.stalkMap_id]
    rfl
  map_comp {S₁ S₂ S₃} f g := by
    apply ConcreteCategory.hom_ext
    intro σ
    ext x
    dsimp [QMap]
    refine Quotient.inductionOn' (σ.1 (f.unop.left (g.unop.left x))) fun a => ?_
    change Quotient.mk (QSetoid Q _)
      ((Scheme.Hom.stalkMap (g.unop.left ≫ f.unop.left) x).hom a) = _
    rw [Scheme.Hom.stalkMap_comp]
    rfl

private def toBaseOverSpec {k : Type} [Field k] (S : SchemeOver k) : S ⟶ overSpec k k :=
  Over.homMk S.hom (by
    dsimp [overSpec]
    rw [Spec.map_id, Category.comp_id])

/-- Natural transformation to the terminal `k`-scheme `Spec k`. -/
private def sheafQuotPi (k : Type) [Field k] (Q : RingQuotSys) :
    sheafQuotFunctor k Q ⟶ CategoryTheory.yoneda.obj (overSpec k k) where
  app S := TypeCat.ofHom fun _ => toBaseOverSpec S.unop
  naturality {S₁ S₂} f := by
    apply ConcreteCategory.hom_ext
    intro σ
    apply Over.OverMorphism.ext
    dsimp [CategoryTheory.yoneda, toBaseOverSpec]
    exact (Over.w f.unop).symm

/-- Canonical global section of `sheafQuotFunctor k Q` on `Spec A` attached to `a : A`. -/
private def specToFunctor {k : Type} [Field k] (Q : RingQuotSys) (A : Type)
    [CommRing A] [Algebra k A] (a : A) :
    (sheafQuotFunctor k Q).obj (op (overSpec k A)) :=
  let s : Γ(Spec (CommRingCat.of A), ⊤) := (Scheme.ΓSpecIso (CommRingCat.of A)).inv a
  ⟨fun y => Quotient.mk (QSetoid Q _) ((Spec (CommRingCat.of A)).presheaf.germ ⊤ y trivial s),
   fun _ => ⟨⊤, trivial, s, fun _ _ => rfl⟩⟩

private lemma specToFunctor_map {k : Type} [Field k] (Q : RingQuotSys)
    {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (f : A →ₐ[k] B) (a : A) :
    (sheafQuotFunctor k Q).map (overSpecMap f).op (specToFunctor Q A a) =
      specToFunctor Q B (f a) := by
  apply Subtype.ext
  funext y
  let y' : Spec (CommRingCat.of B) := y
  change Quotient.mk (QSetoid Q _)
      ((Scheme.Hom.stalkMap (Spec.map (CommRingCat.ofHom f.toRingHom)) y').hom
        ((Spec (CommRingCat.of A)).presheaf.germ ⊤
          ((Spec.map (CommRingCat.ofHom f.toRingHom)) y') trivial
          ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a))) =
    Quotient.mk (QSetoid Q _)
      ((Spec (CommRingCat.of B)).presheaf.germ ⊤ y' trivial
        ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (f a)))
  congr 1
  have happ : (Spec.map (CommRingCat.ofHom f.toRingHom)).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv (f a) := by
    have hnat := congrArg (fun h : CommRingCat.of A ⟶ Γ(Spec (CommRingCat.of B), ⊤) => h.hom a)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f.toRingHom))
    exact hnat.symm
  have hgerm := congrArg (fun h : Γ(Spec (CommRingCat.of A), ⊤) ⟶
      (Spec (CommRingCat.of B)).presheaf.stalk y' =>
    h.hom ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a))
    (Scheme.Hom.germ_stalkMap (Spec.map (CommRingCat.ofHom f.toRingHom)) ⊤ y' trivial)
  exact hgerm.trans (by
    change (Spec (CommRingCat.of B)).presheaf.germ ⊤ y' trivial
        ((Spec.map (CommRingCat.ofHom f.toRingHom)).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) =
      (Spec (CommRingCat.of B)).presheaf.germ ⊤ y' trivial
        ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (f a))
    exact congrArg ((Spec (CommRingCat.of B)).presheaf.germ ⊤ y' trivial).hom happ)

private lemma local_localization_bijective (A : Type) [CommRing A] [IsLocalRing A] :
    Function.Bijective (algebraMap A (Localization.AtPrime (IsLocalRing.maximalIdeal A))) := by
  let L := Localization.AtPrime (IsLocalRing.maximalIdeal A)
  constructor
  · intro x y hxy
    obtain ⟨c, hc⟩ := IsLocalization.eq_iff_exists (M := (IsLocalRing.maximalIdeal A).primeCompl)
      (S := L).mp hxy
    have hcu : IsUnit c.1 := by
      by_contra hnu
      exact c.2 ((IsLocalRing.mem_maximalIdeal c.1).mpr hnu)
    exact hcu.mul_left_cancel hc
  · intro z
    obtain ⟨⟨a, c⟩, hc⟩ := IsLocalization.mk'_surjective (IsLocalRing.maximalIdeal A).primeCompl z
    have hcu : IsUnit c.1 := by
      by_contra hnu
      exact c.2 ((IsLocalRing.mem_maximalIdeal c.1).mpr hnu)
    obtain ⟨u, hu⟩ := hcu
    refine ⟨a * (u⁻¹ : Aˣ).1, ?_⟩
    rw [← hc, eq_comm, IsLocalization.mk'_eq_iff_eq_mul, ← hu]
    simp only [map_mul, mul_assoc]
    rw [← map_mul (algebraMap A L) (u⁻¹ : Aˣ).1 u.1, Units.inv_mul, map_one, mul_one]

private def localStalkRingEquiv (A : Type) [CommRing A] [IsLocalRing A] :
    (Spec (CommRingCat.of A)).presheaf.stalk (IsLocalRing.closedPoint A) ≃+* A :=
  let e₁ : (Spec (CommRingCat.of A)).presheaf.stalk (IsLocalRing.closedPoint A) ≃+*
      Localization.AtPrime (IsLocalRing.closedPoint A).asIdeal :=
    ((Spec.stalkIso (CommRingCat.of A) (IsLocalRing.closedPoint A)).commRingCatIsoToRingEquiv)
  let e₂ : A ≃+* Localization.AtPrime (IsLocalRing.maximalIdeal A) :=
    RingEquiv.ofBijective _ (local_localization_bijective A)
  e₁.trans e₂.symm

private lemma localStalkRingEquiv_germ (A : Type) [CommRing A] [IsLocalRing A] (a : A) :
    localStalkRingEquiv A ((Spec (CommRingCat.of A)).presheaf.germ ⊤
      (IsLocalRing.closedPoint A) trivial ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) = a := by
  have h1 := congrArg (fun h : CommRingCat.of A ⟶
      (Spec (CommRingCat.of A)).presheaf.stalk (IsLocalRing.closedPoint A) => h.hom a)
    (Spec.algebraMap_stalkIso_inv (R := CommRingCat.of A) (IsLocalRing.closedPoint A))
  dsimp at h1
  let e₂ : A ≃+* Localization.AtPrime (IsLocalRing.maximalIdeal A) :=
    RingEquiv.ofBijective _ (local_localization_bijective A)
  have h2 : (Spec.stalkIso (CommRingCat.of A) (IsLocalRing.closedPoint A)).hom.hom
      ((Spec (CommRingCat.of A)).presheaf.germ ⊤ (IsLocalRing.closedPoint A) trivial
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) =
      algebraMap A (Localization.AtPrime (IsLocalRing.maximalIdeal A)) a := by
    rw [← h1]
    exact ConcreteCategory.congr_hom
      (Spec.stalkIso (CommRingCat.of A) (IsLocalRing.closedPoint A)).inv_hom_id _
  change e₂.symm ((Spec.stalkIso (CommRingCat.of A) (IsLocalRing.closedPoint A)).hom.hom _) = a
  rw [h2]
  exact e₂.symm_apply_apply a

/-- Equivalence between `QType Q A` and `(sheafQuotFunctor k Q)(Spec A)` for any local
`k`-algebra `A`. -/
private def localQuotEquiv (Q : RingQuotSys) (k A : Type) [Field k] [CommRing A] [Algebra k A]
    [IsLocalRing A] :
    QType Q A ≃ (sheafQuotFunctor k Q).obj (op (overSpec k A)) where
  toFun := Quotient.lift (specToFunctor Q A) fun a b hab => by
    apply Subtype.ext
    funext y
    change Quotient.mk (QSetoid Q _) _ = Quotient.mk (QSetoid Q _) _
    exact Quotient.sound (Q.map_rel _ (Q.map_rel _ hab))
  invFun σ := QMap Q (localStalkRingEquiv A).toRingHom (σ.1 (IsLocalRing.closedPoint A))
  left_inv q := by
    refine Quotient.inductionOn' q fun a => ?_
    change Quotient.mk (QSetoid Q _) (localStalkRingEquiv A _) = Quotient.mk (QSetoid Q _) a
    rw [localStalkRingEquiv_germ]
  right_inv σ := by
    obtain ⟨U, hxU, s, hs⟩ := σ.2 (IsLocalRing.closedPoint A)
    have hU : U = ⊤ := Opens.ext (Set.eq_univ_iff_forall.mpr fun p =>
      ((PrimeSpectrum.le_iff_specializes p (IsLocalRing.closedPoint A)).mp le_top).mem_open
        U.isOpen hxU)
    subst hU
    set a : A := (Scheme.ΓSpecIso (CommRingCat.of A)).hom s
    have hs_eq : s = (Scheme.ΓSpecIso (CommRingCat.of A)).inv a := by
      change s = ((Scheme.ΓSpecIso (CommRingCat.of A)).hom ≫
        (Scheme.ΓSpecIso (CommRingCat.of A)).inv).hom s
      rw [(Scheme.ΓSpecIso (CommRingCat.of A)).hom_inv_id]
      rfl
    have hσ_eq : σ = specToFunctor Q A a := by
      apply Subtype.ext
      funext y
      exact (hs y trivial).trans (by rw [hs_eq]; rfl)
    rw [hσ_eq]
    dsimp [QMap, specToFunctor]
    change specToFunctor Q A (localStalkRingEquiv A _) = specToFunctor Q A a
    rw [localStalkRingEquiv_germ]

private lemma localQuotEquiv_mk (Q : RingQuotSys) (k A : Type) [Field k] [CommRing A]
    [Algebra k A] [IsLocalRing A] (a : A) :
    localQuotEquiv Q k A (Quotient.mk (QSetoid Q A) a) = specToFunctor (k := k) Q A a :=
  rfl

private lemma localQuotEquiv_map (Q : RingQuotSys) (k : Type) [Field k]
    {A B : Type} [CommRing A] [Algebra k A] [IsLocalRing A]
    [CommRing B] [Algebra k B] [IsLocalRing B] (f : A →ₐ[k] B) (q : QType Q A) :
    (sheafQuotFunctor k Q).map (overSpecMap f).op (localQuotEquiv Q k A q) =
      localQuotEquiv Q k B (QMap Q f.toRingHom q) := by
  refine Quotient.inductionOn' q fun a => ?_
  exact specToFunctor_map Q f a

private lemma poly_comp_X_pow_inj {k : Type} [Field k] (n : ℕ) (hn : 0 < n)
    {p₁ p₂ : Polynomial k} (h : p₁.comp (Polynomial.X ^ n) = p₂.comp (Polynomial.X ^ n)) :
    p₁ = p₂ := by
  have hsub : (p₁ - p₂).comp (Polynomial.X ^ n) = 0 := by
    rw [Polynomial.sub_comp, h, sub_self]
  by_contra hne
  have hne' : p₁ - p₂ ≠ 0 := sub_ne_zero.mpr hne
  have hdeg := congrArg Polynomial.natDegree hsub
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, Polynomial.natDegree_zero] at hdeg
  rcases mul_eq_zero.mp hdeg with hfd | hnd
  · have hc := Polynomial.eq_C_of_natDegree_eq_zero hfd
    rw [hc, Polynomial.C_comp] at hsub
    rw [hc, hsub] at hne'
    exact hne' rfl
  · exact hn.ne' hnd

private lemma spec_X_pow_surjective {k : Type} [Field k] [IsAlgClosed k]
    (n : ℕ) (hn : 0 < n) :
    Function.Surjective (Spec.map (CommRingCat.ofHom
      (Polynomial.aeval (R := k) (Polynomial.X ^ n : Polynomial k)).toRingHom)).base := by
  let β : Polynomial k →ₐ[k] Polynomial k := Polynomial.aeval (Polynomial.X ^ n)
  intro (p : PrimeSpectrum (Polynomial k))
  by_cases hp0 : p.asIdeal = ⊥
  · refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
    apply PrimeSpectrum.ext
    ext f
    simp only [AlgHom.toRingHom_eq_coe, Ideal.mem_bot, hp0]
    change f.comp (Polynomial.X ^ n) = 0 ↔ f = 0
    constructor
    · intro hf
      exact poly_comp_X_pow_inj n hn (hf.trans (Polynomial.zero_comp).symm)
    · intro hf
      rw [hf, Polynomial.zero_comp]
  · have : p.asIdeal.IsMaximal := p.isPrime.isMaximal hp0
    obtain ⟨g₀, hg₀_span⟩ := IsPrincipalIdealRing.principal p.asIdeal
    have hg₀_ne : g₀ ≠ 0 := by
      intro h0
      rw [h0] at hg₀_span
      exact hp0 (hg₀_span.trans (by simp))
    have hg₀_not_unit : ¬ IsUnit g₀ := by
      intro hu
      apply p.isPrime.ne_top
      rw [hg₀_span, Ideal.span_singleton_eq_top]
      exact hu
    have hg₀_deg : g₀.degree ≠ 0 := by
      intro h0
      have hc : g₀ = Polynomial.C (g₀.coeff 0) := Polynomial.eq_C_of_degree_eq_zero h0
      apply hg₀_not_unit
      rw [hc]
      have hc0 : g₀.coeff 0 ≠ 0 := by
        intro hc0
        rw [hc, hc0, map_zero] at hg₀_ne
        exact hg₀_ne rfl
      exact isUnit_iff_exists_inv.mpr ⟨Polynomial.C (g₀.coeff 0)⁻¹, by
        rw [← map_mul, mul_inv_cancel₀ hc0, map_one]⟩
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root g₀ hg₀_deg
    have hdiv : Polynomial.X - Polynomial.C a ∣ g₀ := Polynomial.dvd_iff_isRoot.mpr ha
    have hle : p.asIdeal ≤ Ideal.span {Polynomial.X - Polynomial.C a} := by
      rw [hg₀_span, Ideal.span_singleton_le_iff_mem]
      exact Ideal.mem_span_singleton.mpr hdiv
    have hspan_ne_top : Ideal.span {Polynomial.X - Polynomial.C a} ≠ ⊤ := by
      rw [ne_eq, Ideal.span_singleton_eq_top]
      intro hu
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
      simp at hdeg
    have hp_eq : p.asIdeal = Ideal.span {Polynomial.X - Polynomial.C a} :=
      Ideal.IsMaximal.eq_of_le inferInstance hspan_ne_top hle
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a hn
    let q : PrimeSpectrum (Polynomial k) :=
      PrimeSpectrum.comap (Polynomial.aeval b).toRingHom default
    refine ⟨q, ?_⟩
    apply PrimeSpectrum.ext
    refine (Ideal.IsMaximal.eq_of_le inferInstance
      ((Spec.map (CommRingCat.ofHom β.toRingHom)).base q).isPrime.ne_top ?_).symm
    rw [hp_eq, Ideal.span_singleton_le_iff_mem]
    change Polynomial.aeval b ((Polynomial.X - Polynomial.C a).comp (Polynomial.X ^ n)) = 0
    simp [hb]

/-- Shared coarse moduli space theorem for `sheafQuotFunctor k Q` with `M = Spec k`. -/
private theorem isCoarseModuliSpace_sheafQuot (k : Type) [Field k] [IsAlgClosed k]
    (Q : RingQuotSys)
    (hΩ : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (a : Ω), Q.rel Ω a 0)
    (n : ℕ) (hn : 0 < n) (hpow : ∀ (T : Type) [CommRing T] (u : T), Q.rel T (u ^ n) 0) :
    IsCoarseModuliSpace k (sheafQuotFunctor k Q) (overSpec k k) (sheafQuotPi k Q) := by
  constructor
  · intro Ω _ _ _
    have hsub : Subsingleton ((sheafQuotFunctor k Q).obj (op (overSpec k Ω))) := by
      rw [← Equiv.subsingleton_congr (localQuotEquiv Q k Ω)]
      refine ⟨fun q₁ q₂ => ?_⟩
      refine Quotient.inductionOn₂' q₁ q₂ fun a b => ?_
      have h1 : Quotient.mk (QSetoid Q Ω) a = Quotient.mk (QSetoid Q Ω) 0 :=
        Quotient.sound (hΩ Ω a)
      have h2 : Quotient.mk (QSetoid Q Ω) b = Quotient.mk (QSetoid Q Ω) 0 :=
        Quotient.sound (hΩ Ω b)
      exact h1.trans h2.symm
    have hsubM : Subsingleton (overSpec k Ω ⟶ overSpec k k) :=
      ⟨fun f g => Over.OverMorphism.ext (by
        have hcomp : ∀ h : overSpec k Ω ⟶ overSpec k k, h.left = (overSpec k Ω).hom := fun h => by
          have hid : ∀ f₀ : (overSpec k Ω).left ⟶ Spec (CommRingCat.of k),
              f₀ ≫ Spec.map (𝟙 (CommRingCat.of k)) = f₀ := fun f₀ => by
            rw [Spec.map_id, Category.comp_id]
          exact (hid h.left).symm.trans (Over.w h)
        exact (hcomp f).trans (hcomp g).symm)⟩
    constructor
    · intro _ _ _; exact Subsingleton.elim _ _
    · intro y
      refine ⟨specToFunctor (k := k) Q Ω 0, Subsingleton.elim _ _⟩
  · intro Z φ
    let f : overSpec k k ⟶ Z := φ.app (op (overSpec k k)) (specToFunctor (k := k) Q k 0)
    have hpt_k : ∀ y : (overSpec k k).left, y = IsLocalRing.closedPoint k := by
      intro y
      apply PrimeSpectrum.ext
      have hy0 : y.asIdeal = ⊥ :=
        (Ideal.eq_bot_or_top y.asIdeal).resolve_right y.isPrime.ne_top
      have hcp0 : (IsLocalRing.closedPoint k).asIdeal = ⊥ :=
        (Ideal.eq_bot_or_top (IsLocalRing.closedPoint k).asIdeal).resolve_right
          (IsLocalRing.closedPoint k).isPrime.ne_top
      exact hy0.trans hcp0.symm
    refine ⟨f, ?_, ?_⟩
    · ext S : 2
      apply ConcreteCategory.hom_ext
      intro σ
      let kX := overSpec k (Polynomial k)
      let τ : (sheafQuotFunctor k Q).obj (op kX) :=
        specToFunctor (k := k) Q (Polynomial k) Polynomial.X
      let g : kX ⟶ Z := φ.app (op kX) τ
      let ev₀ : Polynomial k →ₐ[k] k := Polynomial.aeval 0
      let α : Polynomial k →ₐ[k] Polynomial k := Polynomial.aeval (0 : Polynomial k)
      let β : Polynomial k →ₐ[k] Polynomial k := Polynomial.aeval (Polynomial.X ^ n)
      have hα_τ : (sheafQuotFunctor k Q).map (overSpecMap α).op τ =
          specToFunctor (k := k) Q (Polynomial k) 0 := by
        simpa [α] using specToFunctor_map Q α Polynomial.X
      have hβ_τ : (sheafQuotFunctor k Q).map (overSpecMap β).op τ =
          specToFunctor (k := k) Q (Polynomial k) 0 := by
        rw [specToFunctor_map Q β Polynomial.X]
        apply Subtype.ext
        funext y
        change Quotient.mk (QSetoid Q _) _ = Quotient.mk (QSetoid Q _) _
        simp only [AlgHom.coe_mk, Polynomial.aeval_X, β]
        apply Quotient.sound
        have hg : (Spec (CommRingCat.of (Polynomial k))).presheaf.germ ⊤ y trivial
            ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv (Polynomial.X ^ n)) =
            ((Spec (CommRingCat.of (Polynomial k))).presheaf.germ ⊤ y trivial
              ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv Polynomial.X)) ^ n := by
          rw [map_pow, map_pow]
        have hg0 : (Spec (CommRingCat.of (Polynomial k))).presheaf.germ ⊤ y trivial
            ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv (0 : Polynomial k)) = 0 := by
          rw [map_zero, map_zero]
        rw [hg, hg0]
        exact hpow _ _
      have hnat_α : overSpecMap α ≫ g =
          φ.app (op kX) ((sheafQuotFunctor k Q).map (overSpecMap α).op τ) :=
        (ConcreteCategory.congr_hom (φ.naturality (overSpecMap α).op) τ).symm
      have hnat_β : overSpecMap β ≫ g =
          φ.app (op kX) ((sheafQuotFunctor k Q).map (overSpecMap β).op τ) :=
        (ConcreteCategory.congr_hom (φ.naturality (overSpecMap β).op) τ).symm
      have hg_eq : overSpecMap α ≫ g = overSpecMap β ≫ g := by
        rw [hnat_α, hnat_β, hα_τ, hβ_τ]
      have hev₀_τ : (sheafQuotFunctor k Q).map (overSpecMap ev₀).op τ =
          specToFunctor (k := k) Q k 0 := by
        simpa [ev₀] using specToFunctor_map Q ev₀ Polynomial.X
      have hev₀_g : overSpecMap ev₀ ≫ g = f := by
        have h := (ConcreteCategory.congr_hom (φ.naturality (overSpecMap ev₀).op) τ).symm
        dsimp [CategoryTheory.yoneda] at h
        rw [hev₀_τ] at h
        exact h
      have hα_fac : overSpecMap α = toBaseOverSpec kX ≫ overSpecMap ev₀ := by
        apply Over.OverMorphism.ext
        change Spec.map (CommRingCat.ofHom α.toRingHom) =
          kX.hom ≫ Spec.map (CommRingCat.ofHom ev₀.toRingHom)
        dsimp [kX, overSpec, overSpecMap]
        rw [← Spec.map_comp]
        congr 1
        rw [← CommRingCat.ofHom_comp]
        congr 1
        apply Polynomial.ringHom_ext
        · intro c
          simp [α, ev₀, Algebra.algebraMap_eq_smul_one]
        · simp [α, ev₀]
      have hα_g : overSpecMap α ≫ g = toBaseOverSpec kX ≫ f := by
        rw [hα_fac, Category.assoc, hev₀_g]
      have hβ_g : overSpecMap β ≫ g = toBaseOverSpec kX ≫ f :=
        hg_eq.symm.trans hα_g
      let z₀ : Z.left := f.left (IsLocalRing.closedPoint k)
      have h_pt : ∀ p : kX.left, g.left p = z₀ := by
        intro p
        obtain ⟨q, rfl⟩ := spec_X_pow_surjective n hn p
        have hpt := congrArg (fun m : kX ⟶ Z => m.left q) hβ_g
        dsimp [overSpecMap] at hpt
        have hq0 : (toBaseOverSpec kX ≫ f).left q = z₀ := by
          change f.left (kX.hom q) = f.left (IsLocalRing.closedPoint k)
          rw [hpt_k (kX.hom q)]
        exact hpt.trans hq0
      let i := Z.left.affineCover.idx z₀
      let fcov : Z.left.affineCover.X i ⟶ Z.left := Z.left.affineCover.f i
      have hrange_g : Set.range g.left.base ⊆ Set.range fcov.base := by
        rintro _ ⟨p, rfl⟩
        rw [h_pt p]
        exact Z.left.affineCover.covers z₀
      have hrange_const : Set.range (kX.hom ≫ f.left).base ⊆ Set.range fcov.base := by
        rintro _ ⟨p, rfl⟩
        change f.left (kX.hom p) ∈ Set.range fcov.base
        rw [hpt_k (kX.hom p)]
        exact Z.left.affineCover.covers z₀
      let g_lift : kX.left ⟶ Z.left.affineCover.X i := IsOpenImmersion.lift fcov g.left hrange_g
      let f_lift : kX.left ⟶ Z.left.affineCover.X i :=
        IsOpenImmersion.lift fcov (kX.hom ≫ f.left) hrange_const
      have hlift_eq : g_lift = f_lift := by
        have hcancel : (overSpecMap β).left ≫ g_lift = (overSpecMap β).left ≫ f_lift := by
          rw [← cancel_mono fcov, Category.assoc, IsOpenImmersion.lift_fac, Category.assoc,
            IsOpenImmersion.lift_fac]
          have h1 : (overSpecMap β).left ≫ g.left = kX.hom ≫ f.left :=
            congrArg Over.Hom.left hβ_g
          rw [h1]
          have hw : (overSpecMap β).left ≫ kX.hom = kX.hom := Over.w (overSpecMap β)
          change kX.hom ≫ f.left = (overSpecMap β).left ≫ (kX.hom ≫ f.left)
          have hassoc : (overSpecMap β).left ≫ (kX.hom ≫ f.left) =
              ((overSpecMap β).left ≫ kX.hom) ≫ f.left :=
            (Category.assoc (overSpecMap β).left (kX.hom : kX.left ⟶ (overSpec k k).left) f.left).symm
          rw [hassoc, hw]
        obtain ⟨φ₁, hφ₁⟩ := Spec.map_surjective g_lift
        obtain ⟨φ₂, hφ₂⟩ := Spec.map_surjective f_lift
        rw [← hφ₁, ← hφ₂] at hcancel ⊢
        change Spec.map (CommRingCat.ofHom β.toRingHom) ≫ Spec.map φ₁ =
          Spec.map (CommRingCat.ofHom β.toRingHom) ≫ Spec.map φ₂ at hcancel
        rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj] at hcancel
        have hring : φ₁ = φ₂ := by
          apply ConcreteCategory.hom_ext
          intro r
          have hβr := ConcreteCategory.congr_hom hcancel r
          change (φ₁ r).comp (Polynomial.X ^ n) = (φ₂ r).comp (Polynomial.X ^ n) at hβr
          exact poly_comp_X_pow_inj n hn hβr
        rw [hring]
      have hg_scheme : g = toBaseOverSpec kX ≫ f := by
        apply Over.OverMorphism.ext
        change g.left = kX.hom ≫ f.left
        have h1 : g.left = g_lift ≫ fcov := (IsOpenImmersion.lift_fac fcov g.left hrange_g).symm
        have h2 : f_lift ≫ fcov = kX.hom ≫ f.left :=
          IsOpenImmersion.lift_fac fcov (kX.hom ≫ f.left) hrange_const
        rw [h1, hlift_eq, h2]
      -- Now compare `(φ.app _ σ).left` and `S.unop.hom ≫ f.left` on the open cover from `σ.2`.
      let U : S.unop.left → S.unop.left.Opens := fun x => (σ.2 x).choose
      have hU_cov : IsOpenCover U := by
        refine Opens.ext (Set.eq_univ_iff_forall.mpr fun x => ?_)
        change x ∈ iSup U
        rw [Opens.mem_iSup]
        exact ⟨x, (σ.2 x).choose_spec.choose⟩
      let 𝒰 := S.unop.left.openCoverOfIsOpenCover U hU_cov
      dsimp [sheafQuotPi, CategoryTheory.yoneda]
      apply Over.OverMorphism.ext
      change (φ.app S σ).left = S.unop.hom ≫ f.left
      refine 𝒰.hom_ext _ _ fun x => ?_
      change (U x).ι ≫ (φ.app S σ).left = (U x).ι ≫ S.unop.hom ≫ f.left
      let Ux : SchemeOver k := Over.mk ((U x).ι ≫ S.unop.hom)
      let ιx : Ux ⟶ S.unop := Over.homMk (U x).ι rfl
      let s_x : Γ(S.unop.left, U x) := (σ.2 x).choose_spec.choose_spec.choose
      let s_top : Γ((U x : Scheme), ⊤) := (U x).topIso.inv s_x
      let alg_Ux : CommRingCat.of k ⟶ Γ((U x : Scheme), ⊤) :=
        (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Ux.hom.appTop
      let φ_Ux : CommRingCat.of (Polynomial k) ⟶ Γ((U x : Scheme), ⊤) :=
        CommRingCat.ofHom (Polynomial.eval₂RingHom alg_Ux.hom s_top)
      let toA1_left : (U x : Scheme) ⟶ kX.left := (U x : Scheme).toSpecΓ ≫ Spec.map φ_Ux
      have htoA1_over : toA1_left ≫ kX.hom = Ux.hom := by
        dsimp [toA1_left, kX, overSpec]
        rw [Category.assoc, ← Spec.map_comp]
        have hcomp_alg : CommRingCat.ofHom (algebraMap k (Polynomial k)) ≫ φ_Ux = alg_Ux := by
          ext c
          change Polynomial.eval₂ alg_Ux.hom s_top (Polynomial.C c) = alg_Ux.hom c
          simp
        rw [hcomp_alg]
        dsimp [alg_Ux]
        have hnat : (U x : Scheme).toSpecΓ ≫ Spec.map Ux.hom.appTop =
            Ux.hom ≫ (Spec (CommRingCat.of k)).toSpecΓ :=
          (Scheme.toSpecΓ_naturality Ux.hom).symm
        rw [Spec.map_comp, ← Category.assoc, hnat, Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv]
        exact Category.comp_id _
      let toA1 : Ux ⟶ kX := Over.homMk toA1_left htoA1_over
      have hpull_eq : (sheafQuotFunctor k Q).map ιx.op σ =
          (sheafQuotFunctor k Q).map toA1.op τ := by
        apply Subtype.ext
        funext y
        have hσy : σ.1 ((U x).ι y) =
            Quotient.mk (QSetoid Q _) (S.unop.left.presheaf.germ (U x) y.1 y.2 s_x) :=
          (σ.2 x).choose_spec.choose_spec.choose_spec y.1 y.2
        change QMap Q ((U x).ι.stalkMap y).hom (σ.1 ((U x).ι y)) =
          QMap Q (toA1_left.stalkMap y).hom
            (Quotient.mk (QSetoid Q _)
              ((Spec (CommRingCat.of (Polynomial k))).presheaf.germ ⊤ (toA1_left y) trivial
                ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv Polynomial.X)))
        rw [hσy]
        change Quotient.mk (QSetoid Q _) (((U x).ι.stalkMap y).hom _) =
          Quotient.mk (QSetoid Q _) ((toA1_left.stalkMap y).hom _)
        congr 1
        have hlhs : ((U x).ι.stalkMap y).hom (S.unop.left.presheaf.germ (U x) y.1 y.2 s_x) =
            (U x : Scheme).presheaf.germ ⊤ y trivial s_top := by
          have hsx_eq : s_x = (U x).topIso.hom s_top := by
            dsimp [s_top]
            exact ConcreteCategory.congr_hom (U x).topIso.inv_hom_id s_x |>.symm
          have hg1 : S.unop.left.presheaf.germ (U x) y.1 y.2 ((U x).topIso.hom s_top) =
              S.unop.left.presheaf.germ ((U x).ι ''ᵁ ⊤) y.1 ⟨y, trivial, rfl⟩ s_top := by
            simp only [Scheme.Opens.topIso]
            change (S.unop.left.presheaf.map (eqToHom (U x).ι_image_top.symm).op ≫
              S.unop.left.presheaf.germ (U x) y.1 y.2).hom s_top = _
            have hres := S.unop.left.presheaf.germ_res (eqToHom (U x).ι_image_top.symm) y.1 y.2
            exact congrArg (fun m : Γ(S.unop.left, (U x).ι ''ᵁ ⊤) ⟶
                S.unop.left.presheaf.stalk y.1 => m.hom s_top) hres
          rw [hsx_eq, hg1, ← (U x).stalkIso_inv y]
          exact congrArg (fun m : Γ(S.unop.left, (U x).ι ''ᵁ ⊤) ⟶
              (U x : Scheme).presheaf.stalk y => m.hom s_top)
            ((U x).germ_stalkIso_inv ⊤ y trivial)
        have hrhs : (toA1_left.stalkMap y).hom
              ((Spec (CommRingCat.of (Polynomial k))).presheaf.germ ⊤ (toA1_left y) trivial
                ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv Polynomial.X)) =
            (U x : Scheme).presheaf.germ ⊤ y trivial s_top := by
          have happ : toA1_left.appTop
              ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv Polynomial.X) = s_top := by
            have h1 : (Spec.map φ_Ux).appTop
                ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv Polynomial.X) =
                (Scheme.ΓSpecIso Γ((U x : Scheme), ⊤)).inv (φ_Ux.hom Polynomial.X) := by
              have hn := congrArg (fun m : CommRingCat.of (Polynomial k) ⟶
                    Γ(Spec Γ((U x : Scheme), ⊤), ⊤) => m.hom Polynomial.X)
                (Scheme.ΓSpecIso_inv_naturality φ_Ux)
              exact hn.symm
            change (U x : Scheme).toSpecΓ.appTop ((Spec.map φ_Ux).appTop
                ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv Polynomial.X)) = s_top
            rw [h1, Scheme.toSpecΓ_appTop]
            have h2 : (Scheme.ΓSpecIso Γ((U x : Scheme), ⊤)).hom
                ((Scheme.ΓSpecIso Γ((U x : Scheme), ⊤)).inv (φ_Ux.hom Polynomial.X)) =
                φ_Ux.hom Polynomial.X :=
              ConcreteCategory.congr_hom (Scheme.ΓSpecIso Γ((U x : Scheme), ⊤)).inv_hom_id _
            rw [h2]
            change Polynomial.eval₂ alg_Ux.hom s_top Polynomial.X = s_top
            exact Polynomial.eval₂_X _ s_top
          have hgs := congrArg (fun m : Γ(kX.left, ⊤) ⟶ (U x : Scheme).presheaf.stalk y =>
              m.hom ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv Polynomial.X))
            (Scheme.Hom.germ_stalkMap toA1_left ⊤ y trivial)
          exact hgs.trans (by
            change (U x : Scheme).presheaf.germ ⊤ y trivial
                (toA1_left.appTop
                  ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv Polynomial.X)) =
              (U x : Scheme).presheaf.germ ⊤ y trivial s_top
            rw [happ])
        exact hlhs.trans hrhs.symm
      have hnat_ι : ιx ≫ φ.app S σ =
          φ.app (op Ux) ((sheafQuotFunctor k Q).map ιx.op σ) :=
        (ConcreteCategory.congr_hom (φ.naturality ιx.op) σ).symm
      have hnat_toA1 : toA1 ≫ g =
          φ.app (op Ux) ((sheafQuotFunctor k Q).map toA1.op τ) :=
        (ConcreteCategory.congr_hom (φ.naturality toA1.op) τ).symm
      have h_eq_over : ιx ≫ φ.app S σ = toA1 ≫ toBaseOverSpec kX ≫ f := by
        rw [hnat_ι, hpull_eq, ← hnat_toA1, hg_scheme]
      have h_left := congrArg Over.Hom.left h_eq_over
      change (U x).ι ≫ (φ.app S σ).left =
          toA1_left ≫ (kX.hom : kX.left ⟶ (overSpec k k).left) ≫ f.left at h_left
      rw [← Category.assoc toA1_left (kX.hom : kX.left ⟶ (overSpec k k).left) f.left,
        htoA1_over] at h_left
      exact h_left.trans (Category.assoc (U x).ι S.unop.hom f.left)
    · intro f' hf'
      have h0 := ConcreteCategory.congr_hom
        (congrArg (fun nt : sheafQuotFunctor k Q ⟶ CategoryTheory.yoneda.obj Z =>
          nt.app (op (overSpec k k))) hf')
        (specToFunctor (k := k) Q k 0)
      have hid_k : toBaseOverSpec (overSpec k k) = 𝟙 (overSpec k k) := by
        apply Over.OverMorphism.ext
        have h1 : (overSpec k k).hom = 𝟙 (overSpec k k).left := by
          dsimp [overSpec]
          exact Spec.map_id (CommRingCat.of k)
        exact h1
      change f = toBaseOverSpec (overSpec k k) ≫ f' at h0
      rw [hid_k, Category.id_comp] at h0
      exact h0.symm

/-! ### Part 1: No hull exists in general -/

private def cubesSubgroup (T : Type) [CommRing T] : AddSubgroup T :=
  AddSubgroup.closure (Set.range fun f : T => f ^ 3)

private def ringQuotCubeSymm : RingQuotSys where
  rel T _ x y :=
    (QuotientAddGroup.mk (s := cubesSubgroup T) x = QuotientAddGroup.mk y) ∨
    (QuotientAddGroup.mk (s := cubesSubgroup T) x = -QuotientAddGroup.mk y)
  iseqv T _ :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.elim (fun h1 => Or.inl h1.symm) (fun h2 => Or.inr (neg_eq_iff_eq_neg.mp h2.symm))
      trans := fun {x y z} hxy hyz => by
        rcases hxy with hxy | hxy <;> rcases hyz with hyz | hyz
        · exact Or.inl (hxy.trans hyz)
        · exact Or.inr (hxy.trans hyz)
        · exact Or.inr (by rw [hxy, hyz])
        · exact Or.inl (by rw [hxy, hyz, neg_neg]) }
  map_rel {T₁ T₂} _ _ φ {x y} h := by
    have hmap : ∀ z ∈ cubesSubgroup T₁, φ z ∈ cubesSubgroup T₂ := by
      intro z hz
      induction hz using AddSubgroup.closure_induction with
      | mem _ ha =>
        rcases ha with ⟨f, rfl⟩
        exact AddSubgroup.subset_closure ⟨φ f, by rw [map_pow]⟩
      | zero => simp [(cubesSubgroup T₂).zero_mem]
      | add _ _ _ _ hx hy => simp [(cubesSubgroup T₂).add_mem hx hy]
      | neg _ _ hx => simp [(cubesSubgroup T₂).neg_mem hx]
    rcases h with h | h
    · left
      rw [QuotientAddGroup.eq] at h ⊢
      simpa [← map_neg, ← map_add] using hmap _ h
    · right
      change QuotientAddGroup.mk (φ x) = QuotientAddGroup.mk (-(φ y))
      rw [QuotientAddGroup.eq]
      change QuotientAddGroup.mk x = QuotientAddGroup.mk (-y) at h
      rw [QuotientAddGroup.eq] at h
      simpa [← map_neg, ← map_add] using hmap _ h

private lemma local_tsze_isLocalRing (k M : Type) [Field k] [AddCommGroup M] [Module k M]
    [Module kᵐᵒᵖ M] [IsCentralScalar k M] :
    IsLocalRing (TrivSqZeroExt k M) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => by
    rcases eq_or_ne x.fst 0 with hx | hx
    · right
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one, hx,
        sub_zero]
      exact isUnit_one
    · left
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
      exact hx.isUnit

private lemma local_tsze_hasResidueField (k M : Type) [Field k] [AddCommGroup M] [Module k M]
    [Module kᵐᵒᵖ M] [IsCentralScalar k M] [IsLocalRing (TrivSqZeroExt k M)] :
    HasResidueField k (TrivSqZeroExt k M) := by
  intro z
  obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective z
  refine ⟨x.fst, ?_⟩
  rw [RingHom.comp_apply, ← hx, ← sub_eq_zero, ← map_sub]
  have hsub : algebraMap k (TrivSqZeroExt k M) x.fst - x = TrivSqZeroExt.inr (-x.snd) := by
    ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
  rw [hsub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    TrivSqZeroExt.isUnit_iff_isUnit_fst]
  simp

private lemma localAugmentation_eq_zero_of_mem {k A : Type} [Field k] [CommRing A] [Algebra k A]
    [IsLocalRing A] (hA : HasResidueField k A) {a : A} (ha : a ∈ IsLocalRing.maximalIdeal A) :
    localAugmentation k A hA a = 0 := by
  let f₀ : k →+* IsLocalRing.ResidueField A := (IsLocalRing.residue A).comp (algebraMap k A)
  let e : k ≃+* IsLocalRing.ResidueField A := RingEquiv.ofBijective f₀ ⟨f₀.injective, hA⟩
  have hres : IsLocalRing.residue A a = 0 := (IsLocalRing.residue_eq_zero_iff a).mpr ha
  change e.symm (IsLocalRing.residue A a) = 0
  rw [hres, map_zero]

private lemma localAugmentation_mem_of_eq_zero {k A : Type} [Field k] [CommRing A] [Algebra k A]
    [IsLocalRing A] (hA : HasResidueField k A) {a : A} (ha : localAugmentation k A hA a = 0) :
    a ∈ IsLocalRing.maximalIdeal A := by
  let f₀ : k →+* IsLocalRing.ResidueField A := (IsLocalRing.residue A).comp (algebraMap k A)
  let e : k ≃+* IsLocalRing.ResidueField A := RingEquiv.ofBijective f₀ ⟨f₀.injective, hA⟩
  change e.symm (IsLocalRing.residue A a) = 0 at ha
  exact (IsLocalRing.residue_eq_zero_iff a).mp (e.symm.map_eq_zero_iff.mp ha)

private lemma part_one :
    ∃ (k : Type) (_ : Field k) (F : (SchemeOver k)ᵒᵖ ⥤ Type) (M : SchemeOver k)
        (π : F ⟶ CategoryTheory.yoneda.obj M) (x : overSpec k k ⟶ M)
        (α : F.obj (op (overSpec k k))),
        IsCoarseModuliSpace k F M π ∧
        π.app (op (overSpec k k)) α = x ∧
        ¬ ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (_ : IsLocalRing R)
            (_ : IsNoetherianRing R) (_ : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
            (hR : HasResidueField k R), IsHull k F α R hR := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let k : Type := AlgebraicClosure (ZMod 3)
  haveI : CharP k 3 :=
    charP_of_injective_ringHom (RingHom.injective (algebraMap (ZMod 3) k)) 3
  let F := sheafQuotFunctor k ringQuotCubeSymm
  let M := overSpec k k
  let π := sheafQuotPi k ringQuotCubeSymm
  let α : F.obj (op (overSpec k k)) := specToFunctor (k := k) ringQuotCubeSymm k 0
  let x : overSpec k k ⟶ M := π.app (op (overSpec k k)) α
  have hΩ : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (a : Ω),
      ringQuotCubeSymm.rel Ω a 0 := by
    intro Ω _ _ _ a
    left
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a (n := 3) (by decide)
    rw [QuotientAddGroup.eq, add_zero, neg_mem_iff]
    exact AddSubgroup.subset_closure ⟨b, by simpa using hb⟩
  have hpow : ∀ (T : Type) [CommRing T] (u : T), ringQuotCubeSymm.rel T (u ^ 3) 0 := by
    intro T _ u
    left
    rw [QuotientAddGroup.eq, add_zero, neg_mem_iff]
    exact AddSubgroup.subset_closure ⟨u, rfl⟩
  have hCMS : IsCoarseModuliSpace k F M π :=
    isCoarseModuliSpace_sheafQuot k ringQuotCubeSymm hΩ 3 (by decide) hpow
  refine ⟨k, inferInstance, F, M, π, x, α, hCMS, rfl, ?_⟩
  rintro ⟨R, _, _, _, _, _, hR, ξ, hnat, hbij, hsmooth⟩
  -- Compare `DualNumber k` and `TrivSqZeroExt k (k × k)`.
  letI hAloc : IsLocalRing (DualNumber k) := local_tsze_isLocalRing k k
  letI hBloc : IsLocalRing (TrivSqZeroExt k (k × k)) := local_tsze_isLocalRing k (k × k)
  haveI : Module.Finite k (DualNumber k) := by
    let e : (k × k) ≃ₗ[k] DualNumber k :=
      { toFun := fun p => TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
        invFun := fun y => (y.fst, y.snd)
        left_inv := fun ⟨a, b⟩ => by ext <;> simp [DualNumber]
        right_inv := fun y => y.inl_fst_add_inr_snd_eq
        map_add' := fun _ _ => by ext <;> simp [DualNumber] <;> ring
        map_smul' := fun _ _ => by ext <;> simp [DualNumber] }
    exact Module.Finite.equiv e
  haveI : Module.Finite k (TrivSqZeroExt k (k × k)) := by
    let e : (k × (k × k)) ≃ₗ[k] TrivSqZeroExt k (k × k) :=
      { toFun := fun p => TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
        invFun := fun y => (y.fst, y.snd)
        left_inv := fun ⟨a, b⟩ => by ext <;> simp
        right_inv := fun y => y.inl_fst_add_inr_snd_eq
        map_add' := fun _ _ => by ext <;> simp <;> ring
        map_smul' := fun _ _ => by ext <;> simp [smul_eq_mul] }
    exact Module.Finite.equiv e
  letI hAart : IsArtinianRing (DualNumber k) := IsArtinianRing.of_finite k (DualNumber k)
  letI hBart : IsArtinianRing (TrivSqZeroExt k (k × k)) :=
    IsArtinianRing.of_finite k (TrivSqZeroExt k (k × k))
  let hAres : HasResidueField k (DualNumber k) := local_tsze_hasResidueField k k
  let hBres : HasResidueField k (TrivSqZeroExt k (k × k)) := local_tsze_hasResidueField k (k × k)
  let p₁ : TrivSqZeroExt k (k × k) →ₐ[k] DualNumber k :=
    { toFun := fun y => TrivSqZeroExt.inl y.fst + TrivSqZeroExt.inr y.snd.1
      map_one' := by ext <;> simp
      map_mul' := fun y z => by ext <;> simp [DualNumber, smul_eq_mul] <;> ring
      map_zero' := by ext <;> simp
      map_add' := fun y z => by ext <;> simp [DualNumber] <;> ring
      commutes' := fun c => by ext <;> simp [DualNumber, TrivSqZeroExt.algebraMap_eq_inl] }
  let p₂ : TrivSqZeroExt k (k × k) →ₐ[k] DualNumber k :=
    { toFun := fun y => TrivSqZeroExt.inl y.fst + TrivSqZeroExt.inr y.snd.2
      map_one' := by ext <;> simp
      map_mul' := fun y z => by ext <;> simp [DualNumber, smul_eq_mul] <;> ring
      map_zero' := by ext <;> simp
      map_add' := fun y z => by ext <;> simp [DualNumber] <;> ring
      commutes' := fun c => by ext <;> simp [DualNumber, TrivSqZeroExt.algebraMap_eq_inl] }
  have hp₁_surj : Function.Surjective p₁ := by
    intro y
    refine ⟨TrivSqZeroExt.inl y.fst + TrivSqZeroExt.inr (y.snd, 0), ?_⟩
    ext <;> simp [p₁, DualNumber]
  have hcube_B_snd : ∀ z ∈ cubesSubgroup (TrivSqZeroExt k (k × k)), z.snd = (0, 0) := by
    intro z hz
    induction hz using AddSubgroup.closure_induction with
    | mem _ ha =>
      rcases ha with ⟨f, rfl⟩
      dsimp only
      have h3 : (3 : k) = 0 := CharP.cast_eq_zero k 3
      have hf3 : f ^ 3 = TrivSqZeroExt.inl (f.fst ^ 3) +
          TrivSqZeroExt.inr ((3 : k) • (f.fst ^ 2 • f.snd)) := by
        rw [pow_succ, pow_two]
        ext <;> simp [smul_eq_mul] <;> ring
      rw [hf3, h3, zero_smul, TrivSqZeroExt.inr_zero, add_zero]
      rfl
    | zero => rfl
    | add x y _ _ hx hy =>
      rw [TrivSqZeroExt.snd_add, hx, hy]
      simp
    | neg x _ hx =>
      rw [TrivSqZeroExt.snd_neg, hx]
      simp
  have haug_nil_in_F : ∀ (M' : Type) [AddCommGroup M'] [Module k M']
      [Module kᵐᵒᵖ M'] [IsCentralScalar k M']
      (hMloc : IsLocalRing (TrivSqZeroExt k M')) (hMart : IsArtinianRing (TrivSqZeroExt k M'))
      (hMres : HasResidueField k (TrivSqZeroExt k M')) (m : M'),
      F.map (overSpecMap (localAugmentation k (TrivSqZeroExt k M') hMres)).op
        (localQuotEquiv ringQuotCubeSymm k (TrivSqZeroExt k M')
          (Quotient.mk (QSetoid ringQuotCubeSymm _) (TrivSqZeroExt.inr m))) = α := by
    intro M' _ _ _ _ hMloc _ hMres m
    rw [localQuotEquiv_map]
    change localQuotEquiv ringQuotCubeSymm k k
      (Quotient.mk (QSetoid ringQuotCubeSymm k)
        (localAugmentation k (TrivSqZeroExt k M') hMres (TrivSqZeroExt.inr m))) = α
    have hm_zero : localAugmentation k (TrivSqZeroExt k M') hMres (TrivSqZeroExt.inr m) = 0 := by
      apply localAugmentation_eq_zero_of_mem
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, TrivSqZeroExt.isUnit_iff_isUnit_fst]
      simp
    rw [hm_zero]
    rfl
  let u₁ : restrictionSet k F α (TrivSqZeroExt k (k × k)) hBres :=
    ⟨localQuotEquiv ringQuotCubeSymm k (TrivSqZeroExt k (k × k))
        (Quotient.mk (QSetoid ringQuotCubeSymm (TrivSqZeroExt k (k × k))) (TrivSqZeroExt.inr (1, 1))),
      haug_nil_in_F (k × k) hBloc hBart hBres (1, 1)⟩
  let u₂ : restrictionSet k F α (TrivSqZeroExt k (k × k)) hBres :=
    ⟨localQuotEquiv ringQuotCubeSymm k (TrivSqZeroExt k (k × k))
        (Quotient.mk (QSetoid ringQuotCubeSymm (TrivSqZeroExt k (k × k))) (TrivSqZeroExt.inr (1, -1))),
      haug_nil_in_F (k × k) hBloc hBart hBres (1, -1)⟩
  let v₀ : restrictionSet k F α (DualNumber k) hAres :=
    ⟨localQuotEquiv ringQuotCubeSymm k (DualNumber k)
        (Quotient.mk (QSetoid ringQuotCubeSymm (DualNumber k)) (TrivSqZeroExt.inr 1)),
      haug_nil_in_F k hAloc hAart hAres 1⟩
  have hu₁₂_ne : u₁ ≠ u₂ := by
    intro heq
    have h1 := (localQuotEquiv ringQuotCubeSymm k (TrivSqZeroExt k (k × k))).injective
      (congrArg Subtype.val heq)
    have hrel := Quotient.exact h1
    rcases hrel with hsub | hadd
    · rw [QuotientAddGroup.eq] at hsub
      have hsnd := congrArg Prod.snd (hcube_B_snd _ hsub)
      simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_neg, TrivSqZeroExt.snd_inr,
        Prod.snd_add, Prod.snd_neg] at hsnd
      have h2 : (2 : k) = 0 := by
        calc (2 : k) = -(-(1 : k) + -(1 : k)) := by ring
          _ = -0 := by rw [hsnd]
          _ = 0 := neg_zero
      have hchar : (2 : k) ≠ 0 := by
        intro h20
        have := (CharP.cast_eq_zero_iff k 3 2).mp (by simpa using h20)
        omega
      exact hchar h2
    · change QuotientAddGroup.mk (TrivSqZeroExt.inr (1, 1)) =
        QuotientAddGroup.mk (-(TrivSqZeroExt.inr (1, -1))) at hadd
      rw [QuotientAddGroup.eq] at hadd
      have hsnd := congrArg Prod.fst (hcube_B_snd _ hadd)
      simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_neg, TrivSqZeroExt.snd_inr,
        Prod.fst_add, Prod.fst_neg] at hsnd
      have h2 : (2 : k) = 0 := by
        calc (2 : k) = -(-(1 : k) + -(1 : k)) := by ring
          _ = -0 := by rw [hsnd]
          _ = 0 := neg_zero
      have hchar : (2 : k) ≠ 0 := by
        intro h20
        have := (CharP.cast_eq_zero_iff k 3 2).mp (by simpa using h20)
        omega
      exact hchar h2
  have hp₁_u₁ : restrictionMap p₁ u₁ = v₀ := by
    apply Subtype.ext
    change (sheafQuotFunctor k ringQuotCubeSymm).map (overSpecMap p₁).op u₁.1 = v₀.1
    dsimp [u₁, v₀]
    rw [localQuotEquiv_map]
    congr 1
    dsimp [QMap]
    apply congrArg (Quotient.mk (QSetoid ringQuotCubeSymm (DualNumber k)))
    ext <;> simp [p₁, DualNumber]
  have hp₁_u₂ : restrictionMap p₁ u₂ = v₀ := by
    apply Subtype.ext
    change (sheafQuotFunctor k ringQuotCubeSymm).map (overSpecMap p₁).op u₂.1 = v₀.1
    dsimp [u₂, v₀]
    rw [localQuotEquiv_map]
    congr 1
    dsimp [QMap]
    apply congrArg (Quotient.mk (QSetoid ringQuotCubeSymm (DualNumber k)))
    ext <;> simp [p₁, DualNumber]
  have hp₂_u₁ : restrictionMap p₂ u₁ = v₀ := by
    apply Subtype.ext
    change (sheafQuotFunctor k ringQuotCubeSymm).map (overSpecMap p₂).op u₁.1 = v₀.1
    dsimp [u₁, v₀]
    rw [localQuotEquiv_map]
    congr 1
    dsimp [QMap]
    apply congrArg (Quotient.mk (QSetoid ringQuotCubeSymm (DualNumber k)))
    ext <;> simp [p₂, DualNumber]
  have hp₂_u₂ : restrictionMap p₂ u₂ = v₀ := by
    apply Subtype.ext
    change (sheafQuotFunctor k ringQuotCubeSymm).map (overSpecMap p₂).op u₂.1 = v₀.1
    dsimp [u₂, v₀]
    rw [localQuotEquiv_map]
    congr 1
    dsimp [QMap]
    change Quotient.mk (QSetoid ringQuotCubeSymm (DualNumber k)) (p₂ (TrivSqZeroExt.inr (1, -1))) =
      Quotient.mk (QSetoid ringQuotCubeSymm (DualNumber k)) (TrivSqZeroExt.inr 1)
    have hp2val : p₂ (TrivSqZeroExt.inr (1, -1)) = TrivSqZeroExt.inr (-1) := by
      ext <;> simp [p₂, DualNumber]
    rw [hp2val]
    apply Quotient.sound
    right
    change QuotientAddGroup.mk (TrivSqZeroExt.inr (-1)) =
      QuotientAddGroup.mk (-(TrivSqZeroExt.inr 1))
    simp
  have hbijA : Function.Bijective (ξ (DualNumber k) hAres) := hbij
  obtain ⟨η, hη⟩ := hbijA.2 v₀
  obtain ⟨w₁, hw₁_p1, hw₁_ξ⟩ :=
    hsmooth (TrivSqZeroExt k (k × k)) (DualNumber k) hBres hAres p₁ hp₁_surj η u₁ (hη.trans hp₁_u₁.symm)
  obtain ⟨w₂, hw₂_p1, hw₂_ξ⟩ :=
    hsmooth (TrivSqZeroExt k (k × k)) (DualNumber k) hBres hAres p₁ hp₁_surj η u₂ (hη.trans hp₁_u₂.symm)
  have hw₁₂_p2 : p₂.comp w₁.1 = p₂.comp w₂.1 := by
    have hn1 := hnat (TrivSqZeroExt k (k × k)) (DualNumber k) hBres hAres p₂ w₁
    have hn2 := hnat (TrivSqZeroExt k (k × k)) (DualNumber k) hBres hAres p₂ w₂
    rw [hw₁_ξ, hp₂_u₁] at hn1
    rw [hw₂_ξ, hp₂_u₂] at hn2
    have heq_loc := hbijA.1 (hn1.trans hn2.symm)
    exact congrArg Subtype.val heq_loc
  have hw₁₂_eq : w₁ = w₂ := by
    apply Subtype.ext
    apply AlgHom.ext
    intro r
    have hfst_1 : (w₁.1 r).fst = (w₂.1 r).fst := by
      have h := congrArg TrivSqZeroExt.fst (AlgHom.congr_fun (hw₁_p1.trans hw₂_p1.symm) r)
      simpa [p₁] using h
    have hsnd_1 : (w₁.1 r).snd.1 = (w₂.1 r).snd.1 := by
      have h := congrArg TrivSqZeroExt.snd (AlgHom.congr_fun (hw₁_p1.trans hw₂_p1.symm) r)
      simpa [p₁] using h
    have hsnd_2 : (w₁.1 r).snd.2 = (w₂.1 r).snd.2 := by
      have h := congrArg TrivSqZeroExt.snd (AlgHom.congr_fun hw₁₂_p2 r)
      simpa [p₂] using h
    apply TrivSqZeroExt.ext
    · exact hfst_1
    · exact Prod.ext hsnd_1 hsnd_2
  rw [hw₁₂_eq] at hw₁_ξ
  exact hu₁₂_ne (hw₁_ξ.symm.trans hw₂_ξ)

/-! ### Part 2: Positive-dimensional hull over a 0-dimensional coarse moduli space -/

private def squaresSubgroup (T : Type) [CommRing T] : AddSubgroup T :=
  AddSubgroup.closure (Set.range fun f : T => f ^ 2)

private def ringQuotSq : RingQuotSys where
  rel T _ x y := x - y ∈ squaresSubgroup T
  iseqv T _ :=
    { refl := fun x => by simp [(squaresSubgroup T).zero_mem]
      symm := fun {x y} h => by simpa [neg_sub] using (squaresSubgroup T).neg_mem h
      trans := fun {x y z} h1 h2 => by
        simpa [sub_add_sub_cancel] using (squaresSubgroup T).add_mem h1 h2 }
  map_rel {T₁ T₂} _ _ φ {x y} h := by
    have hmap : ∀ z ∈ squaresSubgroup T₁, φ z ∈ squaresSubgroup T₂ := by
      intro z hz
      induction hz using AddSubgroup.closure_induction with
      | mem _ ha =>
        rcases ha with ⟨f, rfl⟩
        exact AddSubgroup.subset_closure ⟨φ f, by rw [map_pow]⟩
      | zero => simp [(squaresSubgroup T₂).zero_mem]
      | add _ _ _ _ hx hy => simp [(squaresSubgroup T₂).add_mem hx hy]
      | neg _ _ hx => simp [(squaresSubgroup T₂).neg_mem hx]
    simpa [map_sub] using hmap (x - y) h

private lemma powerSeries_isAdicComplete (k : Type) [Field k] :
    IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries k)) (PowerSeries k) := by
  rw [PowerSeries.maximalIdeal_eq_span_X]
  let I : Ideal (PowerSeries k) := Ideal.span {PowerSeries.X}
  have hpow_I : ∀ n : ℕ, (I ^ n • (⊤ : Submodule (PowerSeries k) (PowerSeries k))) =
      Ideal.span {PowerSeries.X ^ n} := by
    intro n
    simp only [smul_eq_mul, Ideal.mul_top, I, Ideal.span_singleton_pow]
  have hhaus : IsHausdorff I (PowerSeries k) := by
    refine ⟨fun f hf => ?_⟩
    ext d
    have hmem : f ∈ (I ^ (d + 1) • (⊤ : Submodule (PowerSeries k) (PowerSeries k))) :=
      SModEq.zero.mp (hf (d + 1))
    rw [hpow_I (d + 1), Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hmem
    exact hmem d (Nat.lt_succ_self d)
  have hprec : IsPrecomplete I (PowerSeries k) := by
    refine ⟨fun seq hseq => ?_⟩
    refine ⟨PowerSeries.mk fun d => (seq (d + 1)).coeff d, fun n => ?_⟩
    rw [SModEq.sub_mem, hpow_I n, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    intro d hd
    have hdn : d + 1 ≤ n := hd
    have hmod : seq (d + 1) - seq n ∈ Ideal.span {PowerSeries.X ^ (d + 1)} := by
      rw [← hpow_I (d + 1)]
      exact SModEq.sub_mem.mp (hseq hdn)
    rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hmod
    have hcoeff := hmod d (Nat.lt_succ_self d)
    rw [map_sub, sub_eq_zero] at hcoeff
    rw [map_sub, PowerSeries.coeff_mk, ← hcoeff, sub_self]
  exact { toIsHausdorff := hhaus, toIsPrecomplete := hprec }

private lemma nilpotent_maximalIdeal_artin {A : Type} [CommRing A] [IsLocalRing A]
    [IsArtinianRing A] {m : A} (hm : m ∈ IsLocalRing.maximalIdeal A) :
    IsNilpotent m := by
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
  have hmJ : m ∈ (⊥ : Ideal A).jacobson := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact hm
  have hpow : m ^ n ∈ ((⊥ : Ideal A).jacobson) ^ n := Ideal.pow_mem_pow hmJ n
  rw [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at hpow
  exact ⟨n, hpow⟩

private def powerSeriesEvalNilpotent {k A : Type} [Field k] [CommRing A] [Algebra k A]
    (m : A) (N : ℕ) (hN : m ^ N = 0) : PowerSeries k →ₐ[k] A where
  toFun f := Polynomial.aeval m (PowerSeries.trunc (N + 2) f)
  map_one' := by
    rw [PowerSeries.trunc_one, map_one]
  map_mul' f g := by
    have h1 : PowerSeries.trunc (N + 2) (f * g) =
        PowerSeries.trunc (N + 2) ((PowerSeries.trunc (N + 2) f : PowerSeries k) *
          (PowerSeries.trunc (N + 2) g : PowerSeries k)) :=
      (PowerSeries.trunc_trunc_mul_trunc f g).symm
    rw [h1]
    set P : Polynomial k := PowerSeries.trunc (N + 2) f * PowerSeries.trunc (N + 2) g
    have htrunc : ∀ (Q : Polynomial k),
        Polynomial.aeval m (PowerSeries.trunc (N + 2) (Q : PowerSeries k)) =
          Polynomial.aeval m Q := by
      intro Q
      have hdiff : Polynomial.X ^ (N + 2) ∣ (Q - PowerSeries.trunc (N + 2) (Q : PowerSeries k)) := by
        rw [Polynomial.X_pow_dvd_iff]
        intro d hd
        rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, if_pos hd, Polynomial.coeff_coe,
          sub_self]
      rcases hdiff with ⟨R, hR⟩
      have hQ : Q = PowerSeries.trunc (N + 2) (Q : PowerSeries k) + Polynomial.X ^ (N + 2) * R :=
        eq_add_of_sub_eq' hR
      conv_rhs => rw [hQ]
      rw [map_add, map_mul, map_pow, Polynomial.aeval_X]
      have hm2 : m ^ (N + 2) = 0 := by rw [pow_add, hN, zero_mul]
      rw [hm2, zero_mul, add_zero]
    have hcoe : ((PowerSeries.trunc (N + 2) f : PowerSeries k) *
        (PowerSeries.trunc (N + 2) g : PowerSeries k)) = (P : PowerSeries k) := by
      simp [P]
    rw [hcoe, htrunc P, map_mul]
  map_zero' := by simp
  map_add' f g := by simp [map_add]
  commutes' c := by
    rw [← PowerSeries.C_eq_algebraMap, PowerSeries.trunc_C, Polynomial.aeval_C]

private lemma powerSeriesEvalNilpotent_X {k A : Type} [Field k] [CommRing A] [Algebra k A]
    (m : A) (N : ℕ) (hN : m ^ N = 0) :
    powerSeriesEvalNilpotent (k := k) m N hN (PowerSeries.X : PowerSeries k) = m := by
  change Polynomial.aeval m (PowerSeries.trunc (N + 2) (PowerSeries.X : PowerSeries k)) = m
  rw [PowerSeries.trunc_X, Polynomial.aeval_X]

private lemma powerSeriesEvalNilpotent_isLocalHom {k A : Type} [Field k] [CommRing A]
    [Algebra k A] [IsLocalRing A] {m : A} (hm : m ∈ IsLocalRing.maximalIdeal A)
    (N : ℕ) (hN : m ^ N = 0) :
    IsLocalHom (powerSeriesEvalNilpotent (k := k) m N hN).toRingHom := ⟨fun g hg => by
  by_contra hg_nu
  have hg_mem : g ∈ IsLocalRing.maximalIdeal (PowerSeries k) :=
    (IsLocalRing.mem_maximalIdeal g).mpr hg_nu
  rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton] at hg_mem
  rcases hg_mem with ⟨q, rfl⟩
  have hval : (powerSeriesEvalNilpotent (k := k) m N hN) (PowerSeries.X * q) =
      m * (powerSeriesEvalNilpotent (k := k) m N hN) q := by
    rw [map_mul, powerSeriesEvalNilpotent_X]
  have hm_prod : m * (powerSeriesEvalNilpotent (k := k) m N hN) q ∈ IsLocalRing.maximalIdeal A :=
    Ideal.mul_mem_right _ _ hm
  rw [← hval] at hm_prod
  exact (IsLocalRing.mem_maximalIdeal _).mp hm_prod hg⟩

private lemma powerSeries_localAlgHom_unique {k A : Type} [Field k] [CommRing A] [Algebra k A]
    [IsLocalRing A] [IsArtinianRing A] (φ₁ φ₂ : LocalAlgHom k (PowerSeries k) A)
    (hX : φ₁.1 PowerSeries.X = φ₂.1 PowerSeries.X) : φ₁ = φ₂ := by
  apply Subtype.ext
  ext f
  have hXmax : φ₁.1 PowerSeries.X ∈ IsLocalRing.maximalIdeal A := by
    have hXmem : PowerSeries.X ∈ IsLocalRing.maximalIdeal (PowerSeries k) := by
      rw [PowerSeries.maximalIdeal_eq_span_X]
      exact Ideal.subset_span (Set.mem_singleton _)
    haveI := φ₁.2
    exact map_nonunit φ₁.1.toRingHom PowerSeries.X hXmem
  obtain ⟨N, hN⟩ := nilpotent_maximalIdeal_artin hXmax
  have hdiv : PowerSeries.X ^ N ∣ (f - (PowerSeries.trunc N f : PowerSeries k)) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro d hd
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos hd, sub_self]
  rcases hdiv with ⟨g, hg⟩
  have hf : f = (PowerSeries.trunc N f : PowerSeries k) + PowerSeries.X ^ N * g :=
    eq_add_of_sub_eq' hg
  have hev : ∀ (ψ : LocalAlgHom k (PowerSeries k) A), ψ.1 PowerSeries.X = φ₁.1 PowerSeries.X →
      ψ.1 f = Polynomial.aeval (φ₁.1 PowerSeries.X) (PowerSeries.trunc N f) := by
    intro ψ hψX
    conv_lhs => rw [hf]
    rw [map_add, map_mul, map_pow, hψX, hN, zero_mul, add_zero]
    have hpoly : ∀ (Q : Polynomial k),
        ψ.1 (Q : PowerSeries k) = Polynomial.aeval (φ₁.1 PowerSeries.X) Q := by
      intro Q
      induction Q using Polynomial.induction_on' with
      | add p q hp hq => simp [map_add, hp, hq]
      | monomial n a =>
        simp only [Polynomial.coe_monomial, PowerSeries.monomial_eq_C_mul_X_pow]
        rw [map_mul, map_pow, PowerSeries.C_eq_algebraMap, ψ.1.commutes, hψX]
        simp [Polynomial.aeval_monomial]
    exact hpoly (PowerSeries.trunc N f)
  exact (hev φ₁ rfl).trans (hev φ₂ hX.symm).symm

private lemma part_two :
    ∃ (k : Type) (_ : Field k) (F : (SchemeOver k)ᵒᵖ ⥤ Type) (M : SchemeOver k)
        (π : F ⟶ CategoryTheory.yoneda.obj M) (x : overSpec k k ⟶ M)
        (α : F.obj (op (overSpec k k)))
        (R : Type) (_ : CommRing R) (_ : Algebra k R) (_ : IsLocalRing R)
        (_ : IsNoetherianRing R) (_ : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
        (hR : HasResidueField k R),
        IsCoarseModuliSpace k F M π ∧
        π.app (op (overSpec k k)) α = x ∧
        IsHull k F α R hR ∧
        ringKrullDim R ≠ ringKrullDim (completedStalk M x) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let k : Type := AlgebraicClosure (ZMod 2)
  haveI : CharP k 2 :=
    charP_of_injective_ringHom (RingHom.injective (algebraMap (ZMod 2) k)) 2
  let F := sheafQuotFunctor k ringQuotSq
  let M := overSpec k k
  let π := sheafQuotPi k ringQuotSq
  let α : F.obj (op (overSpec k k)) := specToFunctor (k := k) ringQuotSq k 0
  let x : overSpec k k ⟶ M := π.app (op (overSpec k k)) α
  have hΩ : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (a : Ω),
      ringQuotSq.rel Ω a 0 := by
    intro Ω _ _ _ a
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a (n := 2) (by decide)
    change a - 0 ∈ squaresSubgroup Ω
    rw [sub_zero]
    exact AddSubgroup.subset_closure ⟨b, by simpa using hb⟩
  have hpow : ∀ (T : Type) [CommRing T] (u : T), ringQuotSq.rel T (u ^ 2) 0 := by
    intro T _ u
    change u ^ 2 - 0 ∈ squaresSubgroup T
    rw [sub_zero]
    exact AddSubgroup.subset_closure ⟨u, rfl⟩
  have hCMS : IsCoarseModuliSpace k F M π :=
    isCoarseModuliSpace_sheafQuot k ringQuotSq hΩ 2 (by decide) hpow
  let R := PowerSeries k
  have : IsAdicComplete (IsLocalRing.maximalIdeal R) R := powerSeries_isAdicComplete k
  have hRres : HasResidueField k R := by
    intro z
    obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective z
    refine ⟨PowerSeries.constantCoeff f, ?_⟩
    rw [RingHom.comp_apply, ← sub_eq_zero, ← map_sub]
    have hsub : algebraMap k R (PowerSeries.constantCoeff f) - f ∈ IsLocalRing.maximalIdeal R := by
      rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff,
        map_sub, ← PowerSeries.C_eq_algebraMap, PowerSeries.constantCoeff_C, sub_self]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr hsub
  refine ⟨k, inferInstance, F, M, π, x, α, R, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hRres, hCMS, rfl, ?_, ?_⟩
  · -- Prove `IsHull k F α R hRres`.
    let ξ : ∀ (A : Type) [CommRing A] [Algebra k A] [IsLocalRing A] [IsArtinianRing A]
        (hA : HasResidueField k A), LocalAlgHom k R A → restrictionSet k F α A hA :=
      fun A _ _ _ _ hA φ =>
        ⟨localQuotEquiv ringQuotSq k A (Quotient.mk (QSetoid ringQuotSq A) (φ.1 PowerSeries.X)), by
          rw [localQuotEquiv_map]
          have hm : localAugmentation k A hA (φ.1 PowerSeries.X) = 0 := by
            apply localAugmentation_eq_zero_of_mem
            have hXmem : PowerSeries.X ∈ IsLocalRing.maximalIdeal R := by
              rw [PowerSeries.maximalIdeal_eq_span_X]
              exact Ideal.subset_span (Set.mem_singleton _)
            haveI := φ.2
            exact map_nonunit φ.1.toRingHom PowerSeries.X hXmem
          change localQuotEquiv ringQuotSq k k
            (Quotient.mk (QSetoid ringQuotSq k) (localAugmentation k A hA (φ.1 PowerSeries.X))) = α
          rw [hm]
          rfl⟩
    refine ⟨ξ, ?_, ?_, ?_⟩
    · intro A B _ _ _ _ hA _ _ _ _ hB f φ
      apply Subtype.ext
      dsimp [ξ, restrictionMap]
      rw [localQuotEquiv_map]
      rfl
    · -- Bijective on `DualNumber k`.
      letI : IsLocalRing (DualNumber k) := local_tsze_isLocalRing k k
      haveI : Module.Finite k (DualNumber k) := by
        let e : (k × k) ≃ₗ[k] DualNumber k :=
          { toFun := fun p => TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
            invFun := fun y => (y.fst, y.snd)
            left_inv := fun ⟨a, b⟩ => by ext <;> simp [DualNumber]
            right_inv := fun y => y.inl_fst_add_inr_snd_eq
            map_add' := fun _ _ => by ext <;> simp [DualNumber] <;> ring
            map_smul' := fun _ _ => by ext <;> simp [DualNumber] }
        exact Module.Finite.equiv e
      letI : IsArtinianRing (DualNumber k) := IsArtinianRing.of_finite k (DualNumber k)
      let hDN : HasResidueField k (DualNumber k) := local_tsze_hasResidueField k k
      have hsq_DN : ∀ z ∈ squaresSubgroup (DualNumber k), z.snd = 0 := by
        intro z hz
        induction hz using AddSubgroup.closure_induction with
        | mem _ ha =>
          rcases ha with ⟨f, rfl⟩
          have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
          have hf2 : (f ^ 2).snd = 2 * f.fst * f.snd := by
            rw [pow_two]
            simp [smul_eq_mul]
            ring
          rw [hf2, h2, zero_mul, zero_mul]
        | zero => rfl
        | add _ _ _ _ hx hy => simp [hx, hy]
        | neg _ _ hx => simp [hx]
      constructor
      · intro φ₁ φ₂ heq
        have heq' := (localQuotEquiv ringQuotSq k (DualNumber k)).injective (congrArg Subtype.val heq)
        have hrel : (φ₁.1 PowerSeries.X) - (φ₂.1 PowerSeries.X) ∈ squaresSubgroup (DualNumber k) :=
          Quotient.exact heq'
        have hsnd := hsq_DN _ hrel
        have hXmax1 : (φ₁.1 PowerSeries.X).fst = 0 := by
          have hXmem : PowerSeries.X ∈ IsLocalRing.maximalIdeal R := by
            rw [PowerSeries.maximalIdeal_eq_span_X]
            exact Ideal.subset_span (Set.mem_singleton _)
          have hmax := by
            haveI := φ₁.2
            exact map_nonunit φ₁.1.toRingHom PowerSeries.X hXmem
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, TrivSqZeroExt.isUnit_iff_isUnit_fst,
            isUnit_iff_ne_zero, not_not] at hmax
          exact hmax
        have hXmax2 : (φ₂.1 PowerSeries.X).fst = 0 := by
          have hXmem : PowerSeries.X ∈ IsLocalRing.maximalIdeal R := by
            rw [PowerSeries.maximalIdeal_eq_span_X]
            exact Ideal.subset_span (Set.mem_singleton _)
          have hmax := by
            haveI := φ₂.2
            exact map_nonunit φ₂.1.toRingHom PowerSeries.X hXmem
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, TrivSqZeroExt.isUnit_iff_isUnit_fst,
            isUnit_iff_ne_zero, not_not] at hmax
          exact hmax
        have hXeq : φ₁.1 PowerSeries.X = φ₂.1 PowerSeries.X := by
          ext
          · exact hXmax1.trans hXmax2.symm
          · simp only [TrivSqZeroExt.snd_sub, sub_eq_zero] at hsnd
            exact hsnd
        exact powerSeries_localAlgHom_unique φ₁ φ₂ hXeq
      · intro v
        have hv_eq : localQuotEquiv ringQuotSq k (DualNumber k)
            ((localQuotEquiv ringQuotSq k (DualNumber k)).symm v.1) = v.1 :=
          (localQuotEquiv ringQuotSq k (DualNumber k)).apply_symm_apply v.1
        obtain ⟨a, ha⟩ := Quotient.exists_rep ((localQuotEquiv ringQuotSq k (DualNumber k)).symm v.1)
        obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a.fst (n := 2) (by norm_num)
        let m : DualNumber k := TrivSqZeroExt.inr a.snd
        have hm_sq : m ^ 2 = 0 := by
          ext <;> simp [m, pow_two]
        have hm_max : m ∈ IsLocalRing.maximalIdeal (DualNumber k) := by
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, TrivSqZeroExt.isUnit_iff_isUnit_fst]
          simp [m]
        have ha_rel : ringQuotSq.rel (DualNumber k) m a := by
          have hdiff : m - a = -(algebraMap k (DualNumber k) b) ^ 2 := by
            rw [← map_pow, hb]
            ext <;> simp [m, DualNumber, TrivSqZeroExt.algebraMap_eq_inl]
          change m - a ∈ squaresSubgroup (DualNumber k)
          rw [hdiff]
          exact (squaresSubgroup (DualNumber k)).neg_mem
            (AddSubgroup.subset_closure ⟨algebraMap k (DualNumber k) b, rfl⟩)
        refine ⟨⟨powerSeriesEvalNilpotent (k := k) m 2 hm_sq,
          powerSeriesEvalNilpotent_isLocalHom (k := k) hm_max 2 hm_sq⟩, ?_⟩
        apply Subtype.ext
        dsimp [ξ]
        rw [powerSeriesEvalNilpotent_X]
        have hq : Quotient.mk (QSetoid ringQuotSq (DualNumber k)) m =
            Quotient.mk (QSetoid ringQuotSq (DualNumber k)) a := Quotient.sound ha_rel
        rw [hq, ha, hv_eq]
    · intro B A _ _ _ _ hB _ _ _ _ hA f hf_surj u v huv
      have hcharA : CharP A 2 :=
        charP_of_injective_ringHom (RingHom.injective (algebraMap k A)) 2
      have hcharB : CharP B 2 :=
        charP_of_injective_ringHom (RingHom.injective (algebraMap k B)) 2
      have hsq_A : ∀ s ∈ squaresSubgroup A, ∃ r : A, s = r ^ 2 := by
        intro s hs
        induction hs using AddSubgroup.closure_induction with
        | mem _ ha =>
          rcases ha with ⟨r, rfl⟩
          exact ⟨r, rfl⟩
        | zero => exact ⟨0, by simp⟩
        | add _ _ _ _ hx hy =>
          rcases hx with ⟨r₁, rfl⟩
          rcases hy with ⟨r₂, rfl⟩
          refine ⟨r₁ + r₂, ?_⟩
          have h2 : (2 : A) = 0 := CharP.cast_eq_zero A 2
          calc r₁ ^ 2 + r₂ ^ 2 = r₁ ^ 2 + (2 : A) * (r₁ * r₂) + r₂ ^ 2 := by
                rw [h2, zero_mul, add_zero]
            _ = (r₁ + r₂) ^ 2 := by ring
        | neg _ _ hx =>
          rcases hx with ⟨r, rfl⟩
          refine ⟨r, ?_⟩
          have h2 : (2 : A) = 0 := CharP.cast_eq_zero A 2
          exact neg_eq_of_add_eq_zero_left (calc
            r ^ 2 + r ^ 2 = (2 : A) * r ^ 2 := by ring
            _ = 0 := by rw [h2, zero_mul])
      have hv_eq : localQuotEquiv ringQuotSq k B
          ((localQuotEquiv ringQuotSq k B).symm v.1) = v.1 :=
        (localQuotEquiv ringQuotSq k B).apply_symm_apply v.1
      obtain ⟨b₀, hb₀⟩ := Quotient.exists_rep ((localQuotEquiv ringQuotSq k B).symm v.1)
      let c₀ : k := localAugmentation k B hB b₀
      obtain ⟨d₀, hd₀⟩ := IsAlgClosed.exists_pow_nat_eq c₀ (n := 2) (by norm_num)
      let zB : B := b₀ - (algebraMap k B d₀) ^ 2
      have hzB_rel : ringQuotSq.rel B zB b₀ := by
        change zB - b₀ ∈ squaresSubgroup B
        have hdiff : zB - b₀ = -(algebraMap k B d₀) ^ 2 := by simp [zB]
        rw [hdiff]
        exact (squaresSubgroup B).neg_mem
          (AddSubgroup.subset_closure ⟨algebraMap k B d₀, rfl⟩)
      have hzB_aug : localAugmentation k B hB zB = 0 := by
        dsimp [zB]
        rw [map_sub, map_pow, (localAugmentation k B hB).commutes, Algebra.algebraMap_self]
        dsimp [c₀]
        rw [hd₀, sub_self]
      have hzB_max : zB ∈ IsLocalRing.maximalIdeal B :=
        localAugmentation_mem_of_eq_zero hB hzB_aug
      have hv_zB : localQuotEquiv ringQuotSq k B
          (Quotient.mk (QSetoid ringQuotSq B) zB) = v.1 := by
        rw [Quotient.sound hzB_rel, hb₀, hv_eq]
      have haug_comp : (localAugmentation k A hA).comp f = localAugmentation k B hB := by
        ext x₀
        set c : k := localAugmentation k B hB x₀
        set m₀ : B := x₀ - algebraMap k B c
        have hm₀_aug : localAugmentation k B hB m₀ = 0 := by simp [m₀, c]
        obtain ⟨n₀, hn₀⟩ := nilpotent_maximalIdeal_artin (localAugmentation_mem_of_eq_zero hB hm₀_aug)
        have hfm0 : localAugmentation k A hA (f m₀) = 0 :=
          eq_zero_of_pow_eq_zero (by rw [← map_pow, ← map_pow, hn₀, map_zero, map_zero])
        have hx₀ : x₀ = algebraMap k B c + m₀ := by simp [m₀]
        rw [hx₀, map_add, AlgHom.comp_apply, AlgHom.comp_apply, f.commutes,
          (localAugmentation k A hA).commutes, hfm0, add_zero]
        rfl
      have hfzB_aug : localAugmentation k A hA (f zB) = 0 := by
        rw [← AlgHom.comp_apply _ f zB, haug_comp, hzB_aug]
      have hfzB_max : f zB ∈ IsLocalRing.maximalIdeal A :=
        localAugmentation_mem_of_eq_zero hA hfzB_aug
      have huv_val := congrArg Subtype.val huv
      dsimp [ξ, restrictionMap] at huv_val
      rw [← hv_zB, localQuotEquiv_map] at huv_val
      have huv_q := Quotient.exact ((localQuotEquiv ringQuotSq k A).injective huv_val)
      have huv_mem : f zB - u.1 PowerSeries.X ∈ squaresSubgroup A :=
        (ringQuotSq.iseqv A).symm huv_q
      obtain ⟨r, hr_eq⟩ := hsq_A _ huv_mem
      have huX_max : u.1 PowerSeries.X ∈ IsLocalRing.maximalIdeal A := by
        have hXmem : PowerSeries.X ∈ IsLocalRing.maximalIdeal R := by
          rw [PowerSeries.maximalIdeal_eq_span_X]
          exact Ideal.subset_span (Set.mem_singleton _)
        haveI := u.2
        exact map_nonunit u.1.toRingHom PowerSeries.X hXmem
      have hr2_max : r ^ 2 ∈ IsLocalRing.maximalIdeal A := by
        rw [← hr_eq]
        exact (IsLocalRing.maximalIdeal A).sub_mem hfzB_max huX_max
      have hr_aug : localAugmentation k A hA r = 0 := by
        have hpow_aug : (localAugmentation k A hA r) ^ 2 = 0 := by
          rw [← map_pow]
          exact localAugmentation_eq_zero_of_mem hA hr2_max
        exact eq_zero_of_pow_eq_zero hpow_aug
      obtain ⟨r₀, hr₀⟩ := hf_surj r
      let rB : B := r₀ - algebraMap k B (localAugmentation k B hB r₀)
      have hrB_aug : localAugmentation k B hB rB = 0 := by
        simp [rB]
      have hrB_max : rB ∈ IsLocalRing.maximalIdeal B :=
        localAugmentation_mem_of_eq_zero hB hrB_aug
      have hfrB : f rB = r := by
        dsimp [rB]
        rw [map_sub, f.commutes, hr₀]
        have haug_r0 : localAugmentation k B hB r₀ = 0 := by
          rw [← haug_comp, AlgHom.comp_apply, hr₀, hr_aug]
        rw [haug_r0, map_zero, sub_zero]
      let wX : B := zB - rB ^ 2
      have hwX_max : wX ∈ IsLocalRing.maximalIdeal B := by
        apply (IsLocalRing.maximalIdeal B).sub_mem hzB_max
        rw [pow_two]
        exact Ideal.mul_mem_left _ _ hrB_max
      obtain ⟨N, hN⟩ := nilpotent_maximalIdeal_artin hwX_max
      let w : LocalAlgHom k R B :=
        ⟨powerSeriesEvalNilpotent (k := k) wX N hN,
          powerSeriesEvalNilpotent_isLocalHom (k := k) hwX_max N hN⟩
      refine ⟨w, ?_, ?_⟩
      · have hloc_f : IsLocalHom f.toRingHom := ⟨fun a ha => by
          by_contra ha_nu
          have ha_max := (IsLocalRing.mem_maximalIdeal a).mpr ha_nu
          have ha_augB : localAugmentation k B hB a = 0 :=
            localAugmentation_eq_zero_of_mem hB ha_max
          have hfa_augA : localAugmentation k A hA (f a) = 0 := by
            rw [← AlgHom.comp_apply _ f a, haug_comp, ha_augB]
          have hfa_max : f a ∈ IsLocalRing.maximalIdeal A :=
            localAugmentation_mem_of_eq_zero hA hfa_augA
          exact (IsLocalRing.mem_maximalIdeal (f a)).mp hfa_max ha⟩
        let fw : LocalAlgHom k R A :=
          ⟨f.comp w.1, ⟨fun s hs => w.2.map_nonunit s (hloc_f.map_nonunit (w.1 s) hs)⟩⟩
        have hfwX : fw.1 PowerSeries.X = u.1 PowerSeries.X := by
          change f (powerSeriesEvalNilpotent (k := k) wX N hN PowerSeries.X) = u.1 PowerSeries.X
          rw [powerSeriesEvalNilpotent_X]
          dsimp [wX]
          rw [map_sub, map_pow, hfrB, ← hr_eq]
          ring
        exact congrArg Subtype.val (powerSeries_localAlgHom_unique fw u hfwX)
      · apply Subtype.ext
        dsimp [ξ, w]
        rw [powerSeriesEvalNilpotent_X, ← hv_zB]
        congr 1
        apply Quotient.sound
        change wX - zB ∈ squaresSubgroup B
        have hdiff : wX - zB = -(rB ^ 2) := by simp [wX]
        rw [hdiff]
        exact (squaresSubgroup B).neg_mem (AddSubgroup.subset_closure ⟨rB, rfl⟩)
  · -- Prove `ringKrullDim R ≠ ringKrullDim (completedStalk M x)`.
    have hdimR : ringKrullDim R = 1 := IsDiscreteValuationRing.ringKrullDim_eq_one R
    have hdimM : ringKrullDim (completedStalk M x) = 0 := by
      have hpt : x.left.base (IsLocalRing.closedPoint k) = IsLocalRing.closedPoint k := by
        apply PrimeSpectrum.ext
        exact ((Ideal.eq_bot_or_top _).resolve_right
            (x.left.base (IsLocalRing.closedPoint k)).isPrime.ne_top).trans
          ((Ideal.eq_bot_or_top (IsLocalRing.closedPoint k).asIdeal).resolve_right
            (IsLocalRing.closedPoint k).isPrime.ne_top).symm
      have he1 : M.left.presheaf.stalk (x.left.base (IsLocalRing.closedPoint k)) ≃+* k :=
        ((M.left.presheaf.stalkCongr (Inseparable.of_eq hpt)).commRingCatIsoToRingEquiv).trans
          (localStalkRingEquiv k)
      have hmax : IsLocalRing.maximalIdeal
          (M.left.presheaf.stalk (x.left.base (IsLocalRing.closedPoint k))) = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro z hzm
        by_contra hz0
        apply (IsLocalRing.mem_maximalIdeal z).mp hzm
        have hne : he1 z ≠ 0 := fun h => hz0 (he1.injective (h.trans (map_zero he1).symm))
        exact isUnit_iff_exists_inv.mpr ⟨he1.symm (he1 z)⁻¹, by
          apply he1.injective
          rw [map_mul, map_one, he1.apply_symm_apply, mul_inv_cancel₀ hne]⟩
      have hcomp : IsAdicComplete
          (IsLocalRing.maximalIdeal (M.left.presheaf.stalk (x.left.base (IsLocalRing.closedPoint k))))
          (M.left.presheaf.stalk (x.left.base (IsLocalRing.closedPoint k))) := by
        rw [hmax]
        infer_instance
      have hbij_comp : Function.Bijective
          (algebraMap (M.left.presheaf.stalk (x.left.base (IsLocalRing.closedPoint k)))
            (AdicCompletion
              (IsLocalRing.maximalIdeal
                (M.left.presheaf.stalk (x.left.base (IsLocalRing.closedPoint k))))
              (M.left.presheaf.stalk (x.left.base (IsLocalRing.closedPoint k))))) := by
        change Function.Bijective (AdicCompletion.of _ _)
        exact AdicCompletion.of_bijective_iff.mpr hcomp
      let he2 : AdicCompletion
          (IsLocalRing.maximalIdeal
            (M.left.presheaf.stalk (x.left.base (IsLocalRing.closedPoint k))))
          (M.left.presheaf.stalk (x.left.base (IsLocalRing.closedPoint k))) ≃+* k :=
        (RingEquiv.ofBijective _ hbij_comp).symm.trans he1
      exact (ringKrullDim_eq_of_ringEquiv he2).trans (ringKrullDim_eq_zero_of_field k)
    rw [hdimR, hdimM]
    decide

theorem solution_main : type_of% @OMA.S_mo_238769.main :=
  ⟨part_one, part_two⟩

end

end OMA.P_mo_238769

theorem OMA.solution : type_of% @OMA.S_mo_238769.main :=
  OMA.P_mo_238769.solution_main
