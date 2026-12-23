import OMAStatements.S_mo_178130

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe v

noncomputable section

namespace OMA.S_mo_178130

private abbrev res {X : Scheme.{v}} {U V : X.Opens} (h : V ≤ U) :
    Γ(X, U) ⟶ Γ(X, V) := X.presheaf.map (homOfLE h).op

private theorem germ_res {X : Scheme.{v}} [IrreducibleSpace X] {U V : X.Opens}
    [Nonempty U] [Nonempty V] (h : V ≤ U) (a : Γ(X, U)) :
    X.germToFunctionField V (res h a) = X.germToFunctionField U a := by
  apply X.presheaf.germ_res_apply

private theorem global_finite {k : Type v} [Field k] [Finite k] {X : Scheme.{v}}
    (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p] [IsIntegral X] :
    Finite Γ(X, ⊤) := by
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv
  have : Finite Γ(Spec (CommRingCat.of k), ⊤) := Finite.of_injective e e.injective
  have h := finite_appTop_of_universallyClosed k p
  let := p.appTop.hom.toAlgebra
  have : Module.Finite Γ(Spec (CommRingCat.of k), ⊤) Γ(X, ⊤) := h
  exact Module.finite_of_finite Γ(Spec (CommRingCat.of k), ⊤)

-- A nonzero denominator on an integral affine curve gives a finite quotient.
private theorem quotient_finite {k A : Type v} [Field k] [Finite k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] [Ring.KrullDimLE 1 A]
    (d : A) (hd : d ≠ 0) : Finite (A ⧸ Ideal.span {d}) := by
  let I : Ideal A := Ideal.span {d}
  let q : A →+* A ⧸ I := Ideal.Quotient.mk I
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have : Ring.KrullDimLE 0 (A ⧸ I) := by
    apply Ring.krullDimLE_zero_iff.mpr
    intro P hP
    let Q := P.comap q
    have hQ : Q.IsPrime := hP.comap q
    have hdQ : d ∈ Q := by
      change q d ∈ P
      have : q d = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
      simp [this]
    have hQne : Q ≠ ⊥ := fun h ↦ hd (by simpa [h] using hdQ)
    have hmax := (Ring.krullDimLE_one_iff_of_isPrime_bot.mp inferInstance) Q hQne hQ
    rcases Ideal.map_eq_top_or_isMaximal_of_surjective q hq hmax with h | h
    · exact (hP.ne_top (by simpa [Q, Ideal.map_comap_of_surjective q hq] using h)).elim
    · simpa [Q, Ideal.map_comap_of_surjective q hq] using h
  have : Module.Finite k (A ⧸ I) := (Module.finite_iff_krullDimLE_zero k _).mpr inferInstance
  exact Module.finite_of_finite k

private theorem chart_quotient_finite {k : Type v} [Field k] [Finite k] {X : Scheme.{v}}
    (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p] [IsIntegral X]
    (hDim : topologicalKrullDim X ≤ 1) {V : X.Opens} [Nonempty V]
    (hV : IsAffineOpen V) (d : Γ(X, V)) (hd : d ≠ 0) :
    Finite (Γ(X, V) ⧸ Ideal.span {d}) := by
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv
  let : Field Γ(Spec (CommRingCat.of k), ⊤) :=
    (e.toMulEquiv.isField (Field.toIsField k)).toField
  have : Finite Γ(Spec (CommRingCat.of k), ⊤) := Finite.of_injective e e.injective
  let g := p.appLE ⊤ V (by simp)
  have hg : g.hom.FiniteType := p.finiteType_appLE (isAffineOpen_top _) hV (by simp)
  let := g.hom.toAlgebra
  have : Algebra.FiniteType Γ(Spec (CommRingCat.of k), ⊤) Γ(X, V) := hg
  have : Ring.KrullDimLE 1 Γ(X, V) := by
    rw [Ring.krullDimLE_iff, Nat.cast_one, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    change topologicalKrullDim (Spec Γ(X, V)) ≤ 1
    rw [← IsHomeomorph.topologicalKrullDim_eq _ hV.isoSpec.hom.homeomorph.isHomeomorph]
    exact (topologicalKrullDim_subspace_le X V).trans hDim
  exact quotient_finite (k := Γ(Spec (CommRingCat.of k), ⊤)) d hd

-- In each fiber of the finite product of quotients, differences glue to global functions.
set_option maxHeartbeats 1500000 in
private theorem finite_poles {X : Scheme.{v}} [IsIntegral X] [Finite Γ(X, ⊤)]
    {ι : Type v} [Finite ι] (V : ι → X.Opens) (hV : ∀ i, Nonempty (V i))
    (hcover : (⨆ i, V i) = ⊤) (d : ∀ i, Γ(X, V i)) (hd : ∀ i, d i ≠ 0)
    (hf : ∀ i, Finite (Γ(X, V i) ⧸ Ideal.span {d i})) :
    Finite {r : X.functionField //
      ∀ i, ∃ a : Γ(X, V i), X.germToFunctionField (V i) a =
        r * X.germToFunctionField (V i) (d i)} := by
  classical
  have htop : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, by trivial⟩⟩
  let P := {r : X.functionField //
      ∀ i, ∃ a : Γ(X, V i), X.germToFunctionField (V i) a =
        r * X.germToFunctionField (V i) (d i)}
  choose a ha using (fun r : P ↦ r.2)
  let code (r : P) (i : ι) := Ideal.Quotient.mk (Ideal.span {d i}) (a r i)
  let Q := ∀ i, Γ(X, V i) ⧸ Ideal.span {d i}
  have hfiber (q : Q) : Finite {r : P // code r = q} := by
    cases isEmpty_or_nonempty {r : P // code r = q}
    · infer_instance
    · let r₀ : {r : P // code r = q} := Classical.choice ‹_›
      have hdiff (r : {r : P // code r = q}) (i : ι) :
          ∃ b : Γ(X, V i), X.germToFunctionField (V i) b = r.1.1 - r₀.1.1 := by
        have hq : code r.1 i = code r₀.1 i := congrFun (r.2.trans r₀.2.symm) i
        obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hq)
        have hg : X.germToFunctionField (V i) (d i) ≠ 0 :=
          fun h ↦ hd i (X.germToFunctionField_injective _ (h.trans (map_zero _).symm))
        refine ⟨b, mul_right_cancel₀ hg ?_⟩
        have he := congrArg (X.germToFunctionField (V i)) hb
        rw [map_sub, map_mul, ha, ha] at he
        rw [← sub_mul] at he
        exact (mul_comm _ _).trans he.symm
      choose b hb using hdiff
      have hglue (r : {r : P // code r = q}) :
          ∃ g : Γ(X, ⊤), X.germToFunctionField ⊤ g = r.1.1 - r₀.1.1 := by
        have hc : TopCat.Presheaf.IsCompatible X.presheaf V (b r) := by
          intro i j
          have hn : Nonempty ↑(V i ⊓ V j) := by
            have hi := (genericPoint_spec X).mem_open_set_iff (V i).isOpen
            have hj := (genericPoint_spec X).mem_open_set_iff (V j).isOpen
            exact ⟨⟨genericPoint X, hi.mpr (by simpa using hV i), hj.mpr (by simpa using hV j)⟩⟩
          apply X.germToFunctionField_injective (V i ⊓ V j)
          rw [show Opens.infLELeft (V i) (V j) = homOfLE inf_le_left from rfl,
            show Opens.infLERight (V i) (V j) = homOfLE inf_le_right from rfl,
            germ_res inf_le_left, germ_res inf_le_right, hb, hb]
        obtain ⟨g, hg, _⟩ := X.sheaf.existsUnique_gluing' V ⊤
          (fun _ ↦ homOfLE le_top) (le_of_eq hcover.symm) (b r) hc
        have hp : genericPoint X ∈ ⨆ i, V i := by rw [hcover]; trivial
        obtain ⟨i, _⟩ := Opens.mem_iSup.mp hp
        exact ⟨g, (germ_res (U := ⊤) (V := V i) le_top g).symm.trans
          ((congrArg (X.germToFunctionField (V i)) (hg i)).trans (hb r i))⟩
      choose glue hglue using hglue
      apply Finite.of_injective glue
      intro r s h
      apply Subtype.ext
      apply Subtype.ext
      exact sub_left_inj.mp ((hglue r).symm.trans
        ((congrArg (X.germToFunctionField ⊤) h).trans (hglue s)))
  exact Finite.of_injective (fun r : P ↦ (⟨code r, r, rfl⟩ : Σ q : Q, {s : P // code s = q}))
    (fun r s h ↦ congrArg (fun x : Σ q : Q, {s : P // code s = q} ↦ x.2.1) h)

private theorem section_le {X Y : Scheme.{v}} {f : Y ⟶ X} (s : Sections f)
    (U : X.Opens) : U ≤ s.1 ⁻¹ᵁ (f ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, s.2]
  simp

private abbrev eval {X Y : Scheme.{v}} {f : Y ⟶ X} (s : Sections f) (U : X.Opens) :
    Γ(Y, f ⁻¹ᵁ U) ⟶ Γ(X, U) := s.1.appLE _ _ (section_le s U)

private theorem eval_app {X Y : Scheme.{v}} {f : Y ⟶ X} (s : Sections f) (U : X.Opens)
    (a : Γ(X, U)) : eval s U (f.app U a) = a := by
  have h (g : X ⟶ X) (hg : g = 𝟙 X) (e : U ≤ g ⁻¹ᵁ U) : g.appLE U U e a = a := by
    subst g
    change (𝟙 Γ(X, U) ≫ X.presheaf.map (𝟙 (op U))) a = a
    simp
  have he := h (s.1 ≫ f) s.2 (section_le s U)
  have hh := Scheme.Hom.comp_appLE s.1 f U U (section_le s U)
  exact (congrArg (fun m : Γ(X, U) ⟶ Γ(X, U) ↦ m a) hh).symm.trans he

private theorem eval_res {X Y : Scheme.{v}} {f : Y ⟶ X} (s : Sections f) {U V : X.Opens}
    (h : V ≤ U) (a : Γ(Y, f ⁻¹ᵁ U)) :
    eval s V (res (f.preimage_mono h) a) = res h (eval s U a) := by
  simp only [← CommRingCat.comp_apply, eval, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

-- Restrict the generator to a basic open of the second chart and clear its denominator.
private theorem eval_pole_bound {X Y : Scheme.{v}} [IsIntegral X] {f : Y ⟶ X} [IsAffineHom f]
    {U V : X.Opens} [Nonempty U] [Nonempty V] (hV : IsAffineOpen V)
    (t : Γ(Y, f ⁻¹ᵁ U)) :
    ∃ d : Γ(X, V), d ≠ 0 ∧ ∃ b : Γ(Y, f ⁻¹ᵁ V), ∀ s : Sections f,
      X.germToFunctionField V (eval s V b) =
        X.germToFunctionField U (eval s U t) * X.germToFunctionField V d := by
  have hgU := (genericPoint_spec X).mem_open_set_iff U.isOpen |>.mpr (by simpa using ‹Nonempty U›)
  have hgV := (genericPoint_spec X).mem_open_set_iff V.isOpen |>.mpr (by simpa using ‹Nonempty V›)
  obtain ⟨a, ha, hga⟩ := hV.exists_basicOpen_le ⟨genericPoint X, hgU⟩ hgV
  have haV := X.basicOpen_le a
  have ha0 : a ≠ 0 := by
    intro he
    simp [he] at hga
  let W := X.basicOpen a
  let ra := f.app V a
  let L := (res (f.preimage_mono haV)).hom.toAlgebra
  have hloc : @IsLocalization.Away _ _ ra Γ(Y, f ⁻¹ᵁ W) _ L :=
    (hV.preimage f).isLocalization_of_eq_basicOpen ra _ (f.preimage_basicOpen a)
  let w : Γ(Y, f ⁻¹ᵁ W) := res (f.preimage_mono ha) t
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj ra w
  have hde := (pow_ne_zero n ha0)
  refine ⟨a ^ n, hde, b, fun s ↦ ?_⟩
  change w * (res (f.preimage_mono haV)) ra ^ n = res (f.preimage_mono haV) b at hb
  have h : eval s W w * eval s W (res (f.preimage_mono haV) ra) ^ n =
      eval s W (res (f.preimage_mono haV) b) := by
    simpa only [map_mul, map_pow] using congrArg (eval s W) hb
  have hn : Nonempty W := ⟨⟨_, hga⟩⟩
  have ht : eval s W w = res ha (eval s U t) := eval_res s ha t
  have hr : eval s W (res (f.preimage_mono haV) ra) = res haV a :=
    (eval_res s haV ra).trans (congrArg (res haV) (eval_app s V a))
  have he : eval s W (res (f.preimage_mono haV) b) = res haV (eval s V b) :=
    eval_res s haV b
  rw [ht, hr, he] at h
  have e : X.germToFunctionField W (res ha (eval s U t)) *
      X.germToFunctionField W (res haV a) ^ n =
        X.germToFunctionField W (res haV (eval s V b)) := by
    simpa only [map_mul, map_pow] using congrArg (X.germToFunctionField W) h
  rw [germ_res, germ_res, germ_res] at e
  simpa only [map_pow] using e.symm

private theorem eval_determines_section {X Y : Scheme.{v}} [IsIntegral X] {f : Y ⟶ X}
    [IsAffineHom f] {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)
    {s t : Sections f} (h : eval s U = eval t U) : s = t := by
  have : IsAffine (f ⁻¹ᵁ U) := hU.preimage f
  let sU := s.1.resLE (f ⁻¹ᵁ U) U (section_le s U)
  let tU := t.1.resLE (f ⁻¹ᵁ U) U (section_le t U)
  have hres : sU = tU := by
    apply ext_of_isAffine
    have hs : sU.appTop ≫ U.topIso.hom = (f ⁻¹ᵁ U).topIso.hom ≫ eval s U :=
      (arrowResLEAppIso s.1 _ _ (section_le s U)).hom.w.symm
    have ht : tU.appTop ≫ U.topIso.hom = (f ⁻¹ᵁ U).topIso.hom ≫ eval t U :=
      (arrowResLEAppIso t.1 _ _ (section_le t U)).hom.w.symm
    exact (cancel_mono U.topIso.hom).mp (hs.trans (h ▸ ht.symm))
  have hpre : U.ι ≫ s.1 = U.ι ≫ t.1 := by
    simpa only [sU, tU, Scheme.Hom.resLE_comp_ι] using
      congrArg (fun z : U.toScheme ⟶ (f ⁻¹ᵁ U).toScheme ↦ z ≫ (f ⁻¹ᵁ U).ι) hres
  have : IsDominant U.ι := by
    constructor
    rw [DenseRange, U.range_ι]
    exact (preirreducibleSpace_iff_open_dense X).mp inferInstance U.isOpen
      (by simpa using ‹Nonempty U›)
  exact Subtype.ext (ext_of_isDominant_of_isSeparated f (s.2.trans t.2.symm) U.ι hpre)

-- Evaluate a finite set of affine algebra generators in the function field.
private theorem finite_integral_sections {k : Type v} [Field k] [Finite k] {X Y : Scheme.{v}}
    (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p] [IsIntegral X]
    (hDim : topologicalKrullDim X ≤ 1) (f : Y ⟶ X) [IsAffineHom f] [LocallyOfFiniteType f] :
    Finite (Sections f) := by
  classical
  have : CompactSpace X := (quasiCompact_iff_compactSpace p).mp inferInstance
  have : Finite Γ(X, ⊤) := global_finite p
  have hex (x : X) : ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U := by
    obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset (X := X) (U := ⊤)
      (show x ∈ (⊤ : X.Opens) from trivial)
    exact ⟨U, hU, hx⟩
  choose A hA hAmem using hex
  obtain ⟨cover, hc⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (A x : Set X))
    (fun x ↦ (A x).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hAmem x⟩)
  let V (i : cover) := A i
  have hV (i : cover) : Nonempty (V i) := ⟨⟨i, hAmem i⟩⟩
  have hcover : (⨆ i, V i) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hc (Set.mem_univ x))
    obtain ⟨hi', hx⟩ := Set.mem_iUnion.mp hi
    exact Opens.mem_iSup.mpr ⟨⟨i, hi'⟩, hx⟩
  let x := genericPoint X
  let U := A x
  have hU : IsAffineOpen U := hA x
  have hne : Nonempty U := ⟨⟨x, hAmem x⟩⟩
  have hfinite : (f.app U).hom.FiniteType := by
    rw [f.app_eq_appLE]
    exact f.finiteType_appLE hU (hU.preimage f) le_rfl
  let := (f.app U).hom.toAlgebra
  have : Algebra.FiniteType Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := hfinite
  obtain ⟨generators, hgen⟩ := Algebra.FiniteType.out (R := Γ(X, U)) (A := Γ(Y, f ⁻¹ᵁ U))
  let value (a : generators) (s : Sections f) := X.germToFunctionField U (eval s U a)
  have hvalues (a : generators) : (Set.range (value a)).Finite := by
    have hbound (i : cover) := eval_pole_bound (f := f) (U := U) (V := V i) (hA i) a.1
    choose d hd b hb using hbound
    have hf (i : cover) := chart_quotient_finite p hDim (hA i) (d i) (hd i)
    let P : Set X.functionField := {r | ∀ i, ∃ a : Γ(X, V i),
      X.germToFunctionField (V i) a = r * X.germToFunctionField (V i) (d i)}
    have : Finite P := finite_poles V hV hcover d hd hf
    exact (Set.toFinite P).subset (by
      rintro _ ⟨s, rfl⟩
      exact fun i ↦ ⟨eval s (V i) (b i), hb i s⟩)
  let key (s : Sections f) (a : generators) : Set.range (value a) := ⟨value a s, ⟨s, rfl⟩⟩
  have (a : generators) : Finite (Set.range (value a)) := hvalues a
  apply Finite.of_injective key
  intro s t e
  apply eval_determines_section hU
  let evalAlg (s : Sections f) : Γ(Y, f ⁻¹ᵁ U) →ₐ[Γ(X, U)] Γ(X, U) :=
    { toRingHom := (eval s U).hom, commutes' := eval_app s U }
  have ea : evalAlg s = evalAlg t := AlgHom.ext_of_adjoin_eq_top hgen (by
    intro a ha
    exact X.germToFunctionField_injective U
      (congrArg Subtype.val (congrFun e ⟨a, ha⟩)))
  exact CommRingCat.hom_ext (congrArg AlgHom.toRingHom ea)

open CategoryTheory.Limits
open scoped TensorProduct

-- A smooth algebra is locally étale over a polynomial ring. Flatness injects each such
-- localization into its reduced generic fiber.
private theorem smooth_ring_reduced (k A : Type v) [Field k] [CommRing A]
    [Algebra k A] [Algebra.Smooth k A] : _root_.IsReduced A := by
  constructor
  intro a ha
  apply eq_zero_of_localization
  intro m hm
  have : m.IsPrime := hm.isPrime
  obtain ⟨f, hfm, n, hAlg, hTower, he⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := m)
  let P := MvPolynomial (Fin n) k
  let B := Localization.Away f
  let K := FractionRing P
  have : Algebra.IsStandardEtale P B := he
  have : Algebra.FormallyUnramified K (K ⊗[P] B) := inferInstance
  have : _root_.IsReduced (K ⊗[P] B) := Algebra.FormallyUnramified.isReduced_of_field K _
  have : _root_.IsReduced B := isReduced_of_injective
    (Algebra.TensorProduct.includeRight (R := P) (A := K) (B := B))
    (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective P K))
  have hz : algebraMap A B a = 0 := (ha.map (algebraMap A B)).eq_zero
  obtain ⟨⟨_, j, rfl⟩, hj⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) B a).mp hz
  let S := Localization.AtPrime m
  have hu : IsUnit (algebraMap A S f) := IsLocalization.map_units S (⟨f, hfm⟩ : m.primeCompl)
  have hzero : (algebraMap A S f) ^ j * algebraMap A S a = 0 := by
    simpa only [map_mul, map_pow, map_zero] using congrArg (algebraMap A S) hj
  exact ((hu.pow j).mul_right_inj).mp (hzero.trans (mul_zero _).symm)

private theorem smooth_scheme_reduced {k : Type v} [Field k] {X : Scheme.{v}}
    (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] : AlgebraicGeometry.IsReduced X := by
  constructor
  intro U
  constructor
  intro a ha
  apply X.IsSheaf.section_ext
  intro x hx
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hx
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv
  let F := Γ(Spec (CommRingCat.of k), ⊤)
  let : Field F := (e.toMulEquiv.isField (Field.toIsField k)).toField
  let g := p.appLE ⊤ V (by simp)
  have hg : g.hom.Smooth := p.smooth_appLE (isAffineOpen_top _) hV (by simp)
  let := g.hom.toAlgebra
  have : Algebra.Smooth F Γ(X, V) := hg
  have : _root_.IsReduced Γ(X, V) := smooth_ring_reduced F Γ(X, V)
  refine ⟨V, hVU, hxV, ?_⟩
  exact (ha.map (res hVU).hom).eq_zero.trans ((res hVU).hom.map_zero).symm

private theorem point_image_integral {X : Scheme.{v}} (x : X) :
    IsIntegral (X.fromSpecResidueField x).image := by
  let g := X.fromSpecResidueField x
  have : QuasiCompact g := ⟨fun U _ _ ↦ (Set.toFinite (g ⁻¹' U)).isCompact⟩
  have hred : AlgebraicGeometry.IsReduced g.image := by
    constructor
    intro U
    constructor
    intro a ha
    apply g.image.IsSheaf.section_ext
    intro y hy
    obtain ⟨_, ⟨_, ⟨V, hV, rfl⟩, rfl⟩, hyV, hVU⟩ :=
      (X.isBasis_affineOpens.of_isInducing g.imageι.isEmbedding.isInducing).exists_subset_of_mem_open
        hy U.isOpen
    have : _root_.IsReduced Γ(g.image, g.imageι ⁻¹ᵁ V) :=
      isReduced_of_injective (g.toImage.app (g.imageι ⁻¹ᵁ V)).hom
        (g.toImage_app_injective ⟨V, hV⟩)
    have hle : g.imageι ⁻¹ᵁ V ≤ U := hVU
    have hz : res hle a = 0 := (ha.map (res hle).hom).eq_zero
    exact ⟨g.imageι ⁻¹ᵁ V, hle, hyV, hz.trans ((res hle).hom.map_zero).symm⟩
  have hirr : IrreducibleSpace g.image := by
    rw [irreducibleSpace_def]
    change IsIrreducible (Set.univ : Set g.image)
    rw [← g.toImage.denseRange.closure_eq]
    have hr : IsIrreducible (Set.range g.toImage) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ (Spec (X.residueField x))).image _
        g.toImage.continuous.continuousOn
    exact hr.closure
  exact isIntegral_of_irreducibleSpace_of_isReduced _

private def restrictSection {X Y Z : Scheme.{v}} {f : Y ⟶ X} (ι : Z ⟶ X)
    (s : Sections f) : Sections (pullback.snd f ι) := by
  refine ⟨pullback.lift (ι ≫ s.1) (𝟙 Z) ?_, ?_⟩
  · rw [Category.assoc, s.2, Category.comp_id, Category.id_comp]
  · exact pullback.lift_snd _ _ _

-- Restriction to the scheme-theoretic images of the generic points detects sections of a
-- separated morphism on a reduced base.
private theorem finite_reduced_sections {k : Type v} [Field k] [Finite k] {X Y : Scheme.{v}}
    (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p] [AlgebraicGeometry.IsReduced X]
    (hDim : topologicalKrullDim X ≤ 1) (f : Y ⟶ X) [IsAffineHom f] [LocallyOfFiniteType f] :
    Finite (Sections f) := by
  have : CompactSpace X := (quasiCompact_iff_compactSpace p).mp inferInstance
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsNoetherian X := { }
  have : Finite (genericPoints X) :=
    genericPoints.finite TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  let ι (x : genericPoints X) := (X.fromSpecResidueField x.1).imageι
  have (x : genericPoints X) : Finite (Sections (pullback.snd f (ι x))) := by
    have : IsIntegral (X.fromSpecResidueField x.1).image := point_image_integral x.1
    have : IsAffineHom (pullback.snd f (ι x)) :=
      isAffineHom_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback f (ι x))
        ‹IsAffineHom f›
    exact finite_integral_sections (ι x ≫ p)
      (((ι x).isClosedEmbedding.isEmbedding.isInducing.topologicalKrullDim_le).trans hDim)
      (pullback.snd f (ι x))
  let key (s : Sections f) (x : genericPoints X) := restrictSection (ι x) s
  apply Finite.of_injective key
  intro s t h
  apply Subtype.ext
  refine ext_of_fromSpecResidueField_eq s.1 t.1 f (genericPoints X)
    (dense_iff_closure_eq.mpr genericPoints.closure) ?_ (s.2.trans t.2.symm)
  intro x hx
  let j : genericPoints X := ⟨x, hx⟩
  have e : ι j ≫ s.1 = ι j ≫ t.1 := by
    simpa only [key, restrictSection, pullback.lift_fst] using congrArg
      (fun z : Sections (pullback.snd f (ι j)) ↦ z.1 ≫ pullback.fst f (ι j)) (congrFun h j)
  have he := congrArg (fun m ↦ (X.fromSpecResidueField x).toImage ≫ m) e
  simpa only [ι, j, Scheme.Hom.toImage_imageι_assoc] using he

end OMA.S_mo_178130

open OMA.S_mo_178130 in
theorem OMA.solution : type_of% @OMA.S_mo_178130.main := by
  intro k _ _ X _ p _ _ hDim G _ _ _
  have : AlgebraicGeometry.IsReduced X := smooth_scheme_reduced p
  exact finite_reduced_sections p hDim.le G.hom
