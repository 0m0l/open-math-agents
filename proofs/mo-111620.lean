import OMAStatements.S_mo_111620

/-
Crux. For every field k : Type u, every p : ℕ, every Grothendieck topology J
on SchemeOver k, all presheaves F and H of additive commutative groups in
universe u + 1 on SchemeOver k, and every morphism f : F ⟶ H, if f is locally
injective and locally surjective for J, then its restriction to p-primary
components is locally surjective for J. Explicitly, for every object U and
every y ∈ H(U) killed by some power of p, the sieve of arrows g : V ⟶ U for
which there exist x ∈ F(V) and n : ℕ with p ^ n • x = 0 and f_V(x) = H(g)(y)
is a covering sieve of U.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OMA.S_mo_111620

universe u

private abbrev PointPresheaf (k : Type u) [Field k] :=
  (SchemeOver k)ᵒᵖ ⥤ AddCommGrpCat.{u + 1}

private noncomputable def primaryInclusion {k : Type u} [Field k] (p : ℕ)
    (F : PointPresheaf k) : primaryPresheaf p F ⟶ F where
  app T := AddCommGrpCat.ofHom (AddCommGroup.primaryComponent (F.obj T) p).subtype
  naturality _ _ _ := by
    ext
    rfl

private noncomputable def primaryMap {k : Type u} [Field k] (p : ℕ)
    {F H : PointPresheaf k} (f : F ⟶ H) :
    primaryPresheaf p F ⟶ primaryPresheaf p H :=
  factorThroughPrimary (i := primaryInclusion p F ≫ f) (by
    intro T x
    obtain ⟨n, hn⟩ := x.property
    exact ⟨n, by
      change p ^ n • f.app T x.val = 0
      rw [← map_nsmul, hn, map_zero]⟩)

private theorem primaryMap_locallyInjective {k : Type u} [Field k] (p : ℕ)
    (J : GrothendieckTopology (SchemeOver k)) {F H : PointPresheaf k} (f : F ⟶ H)
    [Presheaf.IsLocallyInjective J f] : Presheaf.IsLocallyInjective J (primaryMap p f) where
  equalizerSieve_mem x y h := by
    have heq : f.app _ x.val = f.app _ y.val := congrArg Subtype.val h
    refine J.superset_covering ?_ (Presheaf.equalizerSieve_mem J f x.val y.val heq)
    intro V g hg
    exact Subtype.ext hg

private theorem primaryMap_locallySurjective {k : Type u} [Field k] (p : ℕ)
    (J : GrothendieckTopology (SchemeOver k)) {F H : PointPresheaf k} (f : F ⟶ H)
    [Presheaf.IsLocallyInjective J f] [Presheaf.IsLocallySurjective J f] :
    Presheaf.IsLocallySurjective J (primaryMap p f) where
  imageSieve_mem {U} y := by
    obtain ⟨n, hn⟩ := y.property
    refine J.transitive (Presheaf.imageSieve_mem J f y.val) _ ?_
    rintro V g ⟨x, hx⟩
    have hz : f.app (op V) (p ^ n • x) = f.app (op V) 0 := by
      rw [map_nsmul, hx, ← map_nsmul, hn, map_zero, map_zero]
    refine J.superset_covering ?_ (Presheaf.equalizerSieve_mem J f _ _ hz)
    intro W h hh
    change F.map h.op (p ^ n • x) = F.map h.op 0 at hh
    rw [map_nsmul, map_zero] at hh
    refine ⟨⟨F.map h.op x, n, hh⟩, Subtype.ext ?_⟩
    change f.app (op W) (F.map h.op x) = H.map (h ≫ g).op y.val
    rw [NatTrans.naturality_apply f h.op, hx, op_comp, H.map_comp]
    rfl

private noncomputable def primarySheafificationIso {k : Type u} [Field k] (p : ℕ)
    (F : PointPresheaf k) :
    (fppfSheafify k).obj (primaryPresheaf p F) ≅
      (fppfSheafify k).obj (primaryPresheaf p ((fppfSheafify k).obj F).obj) := by
  let J := Scheme.fppfTopology.over (Spec (CommRingCat.of k))
  let f := toSheafify J F
  letI := primaryMap_locallyInjective p J f
  letI := primaryMap_locallySurjective p J f
  haveI : IsIso ((fppfSheafify k).map (primaryMap p f)) :=
    (J.W_iff _).mp (J.W_of_isLocallyBijective (primaryMap p f))
  exact asIso ((fppfSheafify k).map (primaryMap p f))

private theorem cokernelSections {k : Type u} [Field k]
    {F H : PointPresheaf k} (i : H ⟶ F) (T : (SchemeOver k)ᵒᵖ) :
    Function.Surjective ((cokernel.π i).app T) ∧
      ∀ x : F.obj T, (cokernel.π i).app T x = 0 ↔ x ∈ (i.app T).hom.range := by
  let ev := (evaluation (SchemeOver k)ᵒᵖ AddCommGrpCat.{u + 1}).obj T
  let e₀ := PreservesCokernel.iso ev i
  let e₁ := AddCommGrpCat.cokernelIsoQuotient (i.app T)
  let e : (cokernel i).obj T ≅ AddCommGrpCat.of (F.obj T ⧸ (i.app T).hom.range) := e₀ ≪≫ e₁
  have he : (cokernel.π i).app T ≫ e.hom =
      AddCommGrpCat.ofHom (QuotientAddGroup.mk' (i.app T).hom.range) := by
    change ev.map (cokernel.π i) ≫ e₀.hom ≫ e₁.hom = _
    rw [← Category.assoc, PreservesCokernel.π_iso_hom]
    exact cokernel.π_desc (i.app T) _ _
  have he' (x : F.obj T) :
      e.hom ((cokernel.π i).app T x) = QuotientAddGroup.mk' (i.app T).hom.range x :=
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom he) x
  have hinj := (ConcreteCategory.bijective_of_isIso e.hom).injective
  constructor
  · intro y
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective (i.app T).hom.range (e.hom y)
    exact ⟨x, hinj ((he' x).trans hx)⟩
  · intro x
    rw [← hinj.eq_iff, he', map_zero]
    exact QuotientAddGroup.eq_zero_iff x

private noncomputable def primaryCokernelIso {k : Type u} [Field k] {p : ℕ}
    {F H : PointPresheaf k} {i : H ⟶ F} (hi : LandsInPrimary p i) :
    cokernel (factorThroughPrimary hi) ≅ primaryPresheaf p (cokernel i) := by
  let j := factorThroughPrimary hi
  let q := primaryMap p (cokernel.π i)
  have hvanish : j ≫ q = 0 := by
    ext T x
    apply Subtype.ext
    exact ((cokernelSections i T).2 _).mpr ⟨x, rfl⟩
  let φ := cokernel.desc j q hvanish
  have hφ (T : (SchemeOver k)ᵒᵖ) (x : (primaryPresheaf p F).obj T) :
      φ.app T ((cokernel.π j).app T x) = q.app T x :=
    DFunLike.congr_fun (congrArg (fun η => (η.app T).hom) (cokernel.π_desc j q hvanish)) x
  haveI : IsIso φ := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro T
    rw [ConcreteCategory.isIso_iff_bijective]
    constructor
    · change Function.Injective (φ.app T).hom
      rw [injective_iff_map_eq_zero]
      intro a ha
      obtain ⟨x, rfl⟩ := (cokernelSections j T).1 a
      change φ.app T ((cokernel.π j).app T x) = 0 at ha
      rw [hφ] at ha
      have hx : (cokernel.π i).app T x.val = 0 := congrArg Subtype.val ha
      obtain ⟨y, hy⟩ := ((cokernelSections i T).2 _).mp hx
      exact ((cokernelSections j T).2 _).mpr ⟨y, Subtype.ext hy⟩
    · intro y
      obtain ⟨x, hx⟩ := (cokernelSections i T).1 y.val
      obtain ⟨n, hn⟩ := y.property
      have hz : (cokernel.π i).app T (p ^ n • x) = 0 := by
        rw [map_nsmul, hx, hn]
      obtain ⟨z, hz⟩ := ((cokernelSections i T).2 _).mp hz
      obtain ⟨m, hm⟩ := hi T z
      have hprimary : x ∈ AddCommGroup.primaryComponent (F.obj T) p := by
        refine ⟨n + m, ?_⟩
        change p ^ m • (i.app T).hom z = 0 at hm
        rw [pow_add, mul_nsmul, ← hz, hm]
      refine ⟨(cokernel.π j).app T ⟨x, hprimary⟩, ?_⟩
      exact (hφ T ⟨x, hprimary⟩).trans (Subtype.ext hx)
  exact asIso φ

theorem OMA.solution : type_of% @OMA.S_mo_111620.main := by
  intro p _ k _ _ _ A G i _ _ _ hi
  exact ⟨(fppfSheafify k).mapIso (primaryCokernelIso hi) ≪≫
    primarySheafificationIso p (cokernel (points.map i))⟩
