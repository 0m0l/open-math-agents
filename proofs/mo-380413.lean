import OMAStatements.S_mo_380413

-- Problem: Does every sequence of deformation of singularities eventually become equisingular?
-- Upstream: formal-conjectures statements/mo-380413.lean:0 (declaration OMA.S_mo_380413.main)
-- Credit: @green-notes (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology IsLocalRing

private structure FieldStep : Type 1 where
  carrier : Type
  field : Field carrier
  charZero : CharZero carrier

private noncomputable def nextFieldStep (s : FieldStep) : FieldStep :=
  letI := s.field
  letI := s.charZero
  let R := PowerSeries s.carrier
  let X := Spec (CommRingCat.of R)
  let η : X := genericPoint X
  let iso := Scheme.Spec.residueFieldIso (CommRingCat.of R) η
  have : η.asIdeal.IsPrime := η.isPrime
  let ψ : s.carrier →+* X.residueField η :=
    iso.inv.hom.comp ((algebraMap R η.asIdeal.ResidueField).comp PowerSeries.C)
  { carrier := X.residueField η
    field := inferInstance
    charZero := ⟨fun a b hab => by
      have hinj : Function.Injective ψ := ψ.injective
      rw [← map_natCast ψ a, ← map_natCast ψ b] at hab
      exact Nat.cast_injective (hinj hab)⟩ }

private noncomputable def fieldSeq : ℕ → FieldStep
  | 0 => ⟨ℚ, inferInstance, inferInstance⟩
  | n + 1 => nextFieldStep (fieldSeq n)

private noncomputable instance (n : ℕ) : Field (fieldSeq n).carrier := (fieldSeq n).field
private instance (n : ℕ) : CharZero (fieldSeq n).carrier := (fieldSeq n).charZero

private noncomputable def Rseq (n : ℕ) : Type := PowerSeries (fieldSeq n).carrier

private noncomputable instance (n : ℕ) : CommRing (Rseq n) :=
  inferInstanceAs (CommRing (PowerSeries (fieldSeq n).carrier))

private noncomputable instance (n : ℕ) : IsDomain (Rseq n) :=
  inferInstanceAs (IsDomain (PowerSeries (fieldSeq n).carrier))

private noncomputable instance (n : ℕ) : IsDiscreteValuationRing (Rseq n) :=
  inferInstanceAs (IsDiscreteValuationRing (PowerSeries (fieldSeq n).carrier))

private instance (n : ℕ) : CharZero (Rseq n) :=
  ⟨fun a b hab => Nat.cast_injective (by
    have h := congrArg (PowerSeries.constantCoeff (R := (fieldSeq n).carrier)) hab
    erw [map_natCast, map_natCast] at h
    exact h)⟩

private lemma algebra_countable_of_finiteType (A : Type*) [CommRing A] [Algebra ℚ A]
    [h : Algebra.FiniteType ℚ A] : Countable A := by
  obtain ⟨s, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp h
  have : Countable (s →₀ ℕ) := Finsupp.equivFunOnFinite.injective.countable
  have : Countable (MvPolynomial s ℚ) := by
    let emb : MvPolynomial s ℚ → Finset ((s →₀ ℕ) × ℚ) :=
      fun p => p.support.image fun m => (m, p.coeff m)
    have hemb : Function.Injective emb := by
      intro p q hpq
      ext m
      by_cases hm : m ∈ p.support
      · have hmem : (m, p.coeff m) ∈ emb q := by
          rw [← hpq]
          exact Finset.mem_image_of_mem _ hm
        rcases Finset.mem_image.mp hmem with ⟨m', _, hm'⟩
        rcases Prod.mk.inj hm' with ⟨rfl, hc⟩
        exact hc.symm
      · have h0 : p.coeff m = 0 := Finsupp.notMem_support_iff.mp hm
        by_contra hne
        have hqm : m ∈ q.support := Finsupp.mem_support_iff.mpr (by rw [← h0]; exact Ne.symm hne)
        have hmem : (m, q.coeff m) ∈ emb p := by
          rw [hpq]
          exact Finset.mem_image_of_mem _ hqm
        rcases Finset.mem_image.mp hmem with ⟨m', hm', hm''⟩
        rcases Prod.mk.inj hm'' with ⟨rfl, _⟩
        exact hm hm'
    exact hemb.countable
  exact hf.countable

private lemma powerSeries_uncountable (k : Type*) [Semiring k] [Nontrivial k] :
    ¬ Countable (PowerSeries k) := by
  intro h
  let f : (ℕ → Bool) → PowerSeries k := fun s => PowerSeries.mk fun n => if s n then 1 else 0
  have hinj : Function.Injective f := by
    intro s t hst
    ext n
    have hcoeff := congrArg (PowerSeries.coeff n) hst
    simp only [f, PowerSeries.coeff_mk] at hcoeff
    cases hs : s n <;> cases ht : t n <;> simp_all
  have : Countable (ℕ → Bool) := hinj.countable
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  let d : ℕ → Bool := fun n => !(g n n)
  obtain ⟨n, hn⟩ := hg d
  have := congrFun hn n
  simp [d] at this

private lemma genericFiber_id_iso (X : Scheme) (x : X) :
    Nonempty (Scheme.Hom.fiber (𝟙 X) x ≅ Spec (X.residueField x)) := by
  dsimp [Scheme.Hom.fiber]
  exact ⟨{
    hom := pullback.snd (𝟙 X) (X.fromSpecResidueField x)
    inv := pullback.lift (X.fromSpecResidueField x) (𝟙 _) (by simp)
    hom_inv_id := by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst, ← pullback.condition, Category.comp_id,
          Category.id_comp]
      · simp only [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
    inv_hom_id := by simp only [pullback.lift_snd] }⟩

private lemma closedPoint_residueField_iso (k : Type) [Field k] :
    Nonempty (Spec ((Spec (CommRingCat.of (PowerSeries k))).residueField
      (closedPoint (PowerSeries k))) ≅ Spec (CommRingCat.of k)) := by
  let R := PowerSeries k
  let x : PrimeSpectrum R := closedPoint R
  have : x.asIdeal.IsMaximal := IsLocalRing.maximalIdeal.isMaximal R
  let e1 : (Spec (CommRingCat.of R)).residueField x ≅ CommRingCat.of x.asIdeal.ResidueField :=
    Scheme.Spec.residueFieldIso (CommRingCat.of R) x
  let e1' : IsLocalRing.ResidueField R ≃+* x.asIdeal.ResidueField :=
    RingEquiv.ofBijective (algebraMap (R ⧸ x.asIdeal) x.asIdeal.ResidueField)
      (Ideal.bijective_algebraMap_quotient_residueField x.asIdeal)
  let e2 : IsLocalRing.ResidueField R ≃+* k := PowerSeries.residueFieldOfPowerSeries (k := k)
  let e2iso : CommRingCat.of x.asIdeal.ResidueField ≅ CommRingCat.of k :=
    RingEquiv.toCommRingCatIso (e1'.symm.trans e2)
  exact ⟨Scheme.Spec.mapIso (e1 ≪≫ e2iso).symm.op⟩

private lemma not_isEquisingular (N : ℕ) :
    ¬ OMA.S_mo_380413.IsEquisingular (Rseq N) (𝟙 (Spec (CommRingCat.of (Rseq N)))) := by
  intro ⟨Y, π, hRes, _⟩
  rcases hRes with ⟨_, ⟨p⟩, s, hs⟩
  have hS : LocallyOfFiniteType s := inferInstance
  let XN := Spec (CommRingCat.of (Rseq N))
  have hne : Nonempty XN := inferInstance
  obtain ⟨x, hx⟩ := p.dense_target.nonempty
  obtain ⟨r, hrle, hxr⟩ := (isAffineOpen_top XN).exists_basicOpen_le ⟨x, hx⟩ trivial
  let U := XN.basicOpen r
  have hU : IsAffineOpen U := (isAffineOpen_top XN).basicOpen r
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, Scheme.basicOpen_zero] at hxr
    exact hxr
  let i1 : U.toScheme ⟶ p.target.toScheme := XN.homOfLE hrle
  have : IsOpenImmersion i1 := inferInstance
  let g : Spec Γ(XN, U) ⟶ Spec (CommRingCat.of ℚ) :=
    hU.isoSpec.inv ≫ i1 ≫ p.iso.inv ≫ p.source.ι ≫ s
  have hg : LocallyOfFiniteType g := inferInstance
  obtain ⟨φ, hφ⟩ := Spec.homEquiv.symm.surjective g
  rw [← hφ] at hg
  have hft : RingHom.FiniteType φ.hom :=
    HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType).mp hg
  algebraize [φ.hom]
  have hcnt : Countable Γ(XN, U) := algebra_countable_of_finiteType Γ(XN, U)
  have hloc : IsLocalization.Away r Γ(XN, U) := (isAffineOpen_top XN).isLocalization_basicOpen r
  have hdom : IsDomain Γ(XN, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (Rseq N))).commRingCatIsoToRingEquiv.injective.isDomain _
  have hinj : Function.Injective (algebraMap Γ(XN, ⊤) Γ(XN, U)) := by
    apply IsLocalization.injective (M := Submonoid.powers r) Γ(XN, U)
    rintro y ⟨k, rfl⟩
    exact pow_mem (mem_nonZeroDivisors_of_ne_zero hr0) k
  have hcntTop : Countable Γ(XN, ⊤) := hinj.countable
  have hcntR : Countable (Rseq N) :=
    (Scheme.ΓSpecIso (CommRingCat.of (Rseq N))).commRingCatIsoToRingEquiv.symm.injective.countable
  exact powerSeries_uncountable (fieldSeq N).carrier hcntR

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380413.main) := by
  intro hmain
  let X : ℕ → AlgebraicGeometry.Scheme := fun n =>
    AlgebraicGeometry.Spec (CommRingCat.of (Rseq n))
  let f : ∀ n, X n ⟶ AlgebraicGeometry.Spec (CommRingCat.of (Rseq n)) := fun n => 𝟙 (X n)
  have hflat : ∀ n, AlgebraicGeometry.Flat (f n) ∧ AlgebraicGeometry.LocallyOfFiniteType (f n) :=
    fun n => ⟨inferInstance, inferInstance⟩
  have hfib : ∀ n, Nonempty (OMA.S_mo_380413.genericFiber (Rseq n) (f n) ≅
      OMA.S_mo_380413.specialFiber (Rseq n.succ) (f n.succ)) := by
    intro n
    obtain ⟨e1⟩ := genericFiber_id_iso (X n) (genericPoint (X n))
    obtain ⟨e2⟩ := genericFiber_id_iso (X n.succ)
      (IsLocalRing.closedPoint (CommRingCat.of (Rseq n.succ)))
    obtain ⟨e3⟩ := closedPoint_residueField_iso (fieldSeq n.succ).carrier
    exact ⟨e1 ≪≫ e3.symm ≪≫ e2.symm⟩
  obtain ⟨N, hN⟩ := hmain Rseq X f hflat hfib
  exact not_isEquisingular N (hN N le_rfl)

end
