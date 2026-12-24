import OMAStatements.S_mo_316580

/- Crux (coveringPair_resolution). The two charts give a resolution mapping
to the Čech chains, compatible with the augmentation. The full claim is

  ∀ {X : Scheme.{0}} {A B V : X.Etale} (l : A ⟶ V) (r : B ⟶ V)
    [Mono (l ≫ cechMap V)] [Mono (r ≫ cechMap V)],
    Sieve.ofTwoArrows (l ≫ cechMap V) (r ≫ cechMap V) ∈
      X.smallEtaleTopology (cechTerminal X) →
    ∃ (K : CochainComplex (EtaleAb X) ℤ) (j : K ⟶ cechChains V),
      IsZero (K.X (-2)) ∧ QuasiIso (j ≫ cechAugmentation V).

Let D be the product of the one-point compactifications of the discrete
spaces (ℕ → Bool) × (ℕ → Bool) and ℕ. Form X by gluing two copies of
Spec of the ring of locally constant complex-valued functions on D along
the complement of the pair of infinity points. Let F be the constant
étale sheaf ℤ/2 on X and T the free abelian sheaf on the terminal object
of its small étale site.
There exists α : Abelian.Ext T F 2 with α ≠ 0. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite
open OMA.S_mo_316580

noncomputable section

namespace DoubledOrigin

private def cechArrowHom {X : Scheme.{0}} {V U : X.Etale} (r : V ⟶ U) :
    cechArrow V ⟶ cechArrow U :=
  Arrow.homMk r (𝟙 _) (by
    apply MorphismProperty.Over.Hom.ext
    change r.left ≫ U.hom = V.hom ≫ 𝟙 X
    exact (MorphismProperty.Over.w r).trans (Category.comp_id V.hom).symm)

private def cechAugmentedHom {X : Scheme.{0}} {V U : X.Etale} (r : V ⟶ U) :
    cechAugmented V ⟶ cechAugmented U :=
  (SimplicialObject.Augmented.whiskeringObj _ _ (freeEtaleSheaf X)).map
    (Arrow.mapAugmentedCechNerve (cechArrowHom r))

private theorem cechAugmentedHom_right {X : Scheme.{0}} {V U : X.Etale} (r : V ⟶ U) :
    (cechAugmentedHom r).right = 𝟙 (freeEtaleSheaf X |>.obj (Scheme.Etale.mk (𝟙 X))) := by
  change (freeEtaleSheaf X).map (𝟙 _) = _
  exact (freeEtaleSheaf X).map_id _

private theorem cechAugmentation_natural {X : Scheme.{0}} {V U : X.Etale} (r : V ⟶ U) :
    cechRefinement r ≫ cechAugmentation U = cechAugmentation V := by
  let e := ComplexShape.embeddingDownNat
  let ε := AlgebraicTopology.AlternatingFaceMapComplex.ε (C := EtaleAb X)
  have h := ε.naturality (cechAugmentedHom r)
  change (AlgebraicTopology.alternatingFaceMapComplex _).map (cechAugmentedHom r).left ≫
      ε.app (cechAugmented U) =
    ε.app (cechAugmented V) ≫ (ChainComplex.single₀ _).map (cechAugmentedHom r).right at h
  have hid := (ChainComplex.single₀ (EtaleAb X)).map_id
    ((freeEtaleSheaf X).obj (Scheme.Etale.mk (𝟙 X)))
  rw [cechAugmentedHom_right] at h
  erw [hid, Category.comp_id] at h
  change HomologicalComplex.extendMap
      ((AlgebraicTopology.alternatingFaceMapComplex _).map (cechAugmentedHom r).left) e ≫
    HomologicalComplex.extendMap (ε.app (cechAugmented U)) e =
      HomologicalComplex.extendMap (ε.app (cechAugmented V)) e
  erw [← HomologicalComplex.extendMap_comp, h]
  rfl

private abbrev cechBase (X : Scheme.{0}) : CochainComplex (EtaleAb X) ℤ :=
  ((ChainComplex.single₀ (EtaleAb X)).obj
    ((freeEtaleSheaf X).obj (Scheme.Etale.mk (𝟙 X)))).extend ComplexShape.embeddingDownNat

end DoubledOrigin

namespace FiniteConstantEtale

private def terminalIsTerminal (X : Scheme.{0}) : IsTerminal (Scheme.Etale.mk (𝟙 X)) :=
  IsTerminal.ofUniqueHom
    (fun W => MorphismProperty.Over.homMk W.hom (Category.comp_id _))
    (fun W g => by
      apply MorphismProperty.Over.Hom.ext
      change g.left = W.hom
      have h : g.left ≫ 𝟙 X = W.hom := MorphismProperty.Over.w g
      exact (Category.comp_id _).symm.trans h)

private theorem locallyConstant (X : Scheme.{0}) (A : AddCommGrpCat.{1})
    (hA : Finite A) :
    FiniteLocallyConstant ((constantSheaf X.smallEtaleTopology _).obj A) := by
  intro x
  let W := Scheme.Etale.mk (𝟙 X)
  let J := X.smallEtaleTopology
  refine ⟨W, ⟨x, rfl⟩, A, hA, ⟨?_⟩⟩
  exact (((Over.forget W).pushforwardContinuousSheafificationCompatibility
    AddCommGrpCat.{1} (J.over W) J).app ((Functor.const _).obj A)).symm

variable {X Y : Scheme.{0}} (i : Y ⟶ X)

local instance : MorphismProperty.HasPullbacksAlong (@Etale.{0}) i :=
  ⟨fun g _ => inferInstanceAs (HasPullback g i)⟩

local instance : MorphismProperty.IsStableUnderBaseChangeAlong (@Etale.{0}) i :=
  ⟨Etale.etale_isStableUnderBaseChange.of_isPullback⟩

private def q : X.Etale ⥤ Y.Etale := MorphismProperty.Over.pullback @Etale.{0} ⊤ i

private theorem q_coverPreserving [IsOpenImmersion i] :
    CoverPreserving X.smallEtaleTopology Y.smallEtaleTopology (q i) where
  cover_preserve {W} {S} hS := by
    obtain ⟨ι, Z, f, rfl⟩ := S.exists_eq_ofArrows
    rw [Sieve.functorPushforward_ofArrows, Scheme.ofArrows_mem_smallEtaleTopology_iff]
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff] at hS
    apply Set.eq_univ_of_forall
    intro w
    have hw : pullback.fst W.hom i w ∈ ⋃ a, Set.range (f a).left :=
      hS.symm ▸ Set.mem_univ _
    obtain ⟨a, z, hz⟩ := Set.mem_iUnion.mp hw
    let y := pullback.snd W.hom i w
    have hzy : (Z a).hom z = i y := by
      rw [← MorphismProperty.Over.w (f a)]
      change W.hom ((f a).left z) = _
      rw [hz]
      exact congrArg (fun g : pullback W.hom i ⟶ X => g w) pullback.condition
    obtain ⟨v, hvz, _⟩ :=
      Scheme.Pullback.exists_preimage_pullback (f := (Z a).hom) (g := i) z y hzy
    apply Set.mem_iUnion.mpr
    refine ⟨a, v, ?_⟩
    apply (pullback.fst W.hom i).injective
    change pullback.fst W.hom i
      (pullback.lift (pullback.fst (Z a).hom i ≫ (f a).left)
        (pullback.snd (Z a).hom i) _ v) = _
    have hf : (f a).left ≫ W.hom = (Z a).hom := MorphismProperty.Over.w (f a)
    let l : pullback (Z a).hom i ⟶ pullback W.hom i :=
      pullback.lift (pullback.fst (Z a).hom i ≫ (f a).left)
      (pullback.snd (Z a).hom i)
      (by rw [Category.assoc, hf, pullback.condition])
    have hl : l ≫ pullback.fst W.hom i = pullback.fst (Z a).hom i ≫ (f a).left :=
      pullback.lift_fst _ _ _
    calc
      _ = (l ≫ pullback.fst W.hom i) v := rfl
      _ = (f a).left z := by rw [hl, Scheme.Hom.comp_apply, hvz]
      _ = _ := hz

private def pullbackConstant [IsOpenImmersion i] :
    constantSheaf X.smallEtaleTopology AddCommGrpCat.{1} ⋙ etalePullback i ≅
      constantSheaf Y.smallEtaleTopology AddCommGrpCat.{1} := by
  let J := X.smallEtaleTopology
  let K := Y.smallEtaleTopology
  let D := AddCommGrpCat.{1}
  letI : MorphismProperty.IsStableUnderComposition (@Etale.{0}) :=
    ⟨fun f g hf hg => @Etale.etale_comp _ _ f _ g hf hg⟩
  letI : (q i).IsRightAdjoint :=
    MorphismProperty.isRightAdjoint_pullback @Etale.{0} i (inferInstanceAs (Etale i))
  letI : (q i).IsContinuous J K :=
    Functor.isContinuous_iff_coverPreserving.2 (q_coverPreserving i)
  let adj := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (q i) D J K
  have hterminal : IsTerminal ((q i).obj (Scheme.Etale.mk (𝟙 X))) :=
    IsTerminal.isTerminalObj (q i) _ (terminalIsTerminal X)
  let e := hterminal.uniqueUpToIso (terminalIsTerminal Y)
  let rightIso : (q i).sheafPushforwardContinuous D J K ⋙
        (sheafSections J D).obj (op (Scheme.Etale.mk (𝟙 X))) ≅
        (sheafSections K D).obj (op (Scheme.Etale.mk (𝟙 Y))) :=
    NatIso.ofComponents (fun F => F.obj.mapIso e.symm.op)
      (fun h => (h.hom.naturality e.symm.op.hom).symm)
  exact ((constantSheafAdj J D (terminalIsTerminal X)).comp adj).leftAdjointUniq
    ((constantSheafAdj K D (terminalIsTerminal Y)).ofNatIsoRight rightIso.symm)

theorem constructible (X : Scheme.{0}) (A : AddCommGrpCat.{1}) (hA : Finite A) :
    Constructible ((constantSheaf X.smallEtaleTopology _).obj A) := by
  intro U j hU hj
  refine ⟨1, fun _ => U, fun _ => 𝟙 U, ?_, ?_, ?_⟩
  · intro a
    refine ⟨inferInstance, ?_, ?_⟩
    · simp
    · rw [Category.id_comp]
      let e := (pullbackConstant j).app A
      intro x
      obtain ⟨W, hx, B, hB, ⟨g⟩⟩ := locallyConstant U A hA x
      exact ⟨W, hx, B, hB, ⟨(U.smallEtaleTopology.overPullback _ W).mapIso e ≪≫ g⟩⟩
  · intro a b hab
    exact (hab (Subsingleton.elim _ _)).elim
  · ext x
    simp

end FiniteConstantEtale

end

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Topology Filter
open OMA.S_mo_316580

namespace StoneExample

abbrev BinarySequences := ℕ → Bool
abbrev Rows := BinarySequences × BinarySequences

local instance : TopologicalSpace Rows := ⊥
local instance : DiscreteTopology Rows := ⟨rfl⟩

abbrev ColumnCompactification := OnePoint ℕ
abbrev RowCompactification := OnePoint Rows
abbrev Chart := RowCompactification × ColumnCompactification

instance : Uncountable BinarySequences := by
  rw [uncountable_iff_forall_not_surjective]
  intro f hf
  obtain ⟨n, hn⟩ := hf (fun i => !(f i i))
  have h := congrFun hn n
  change f n n = !(f n n) at h
  cases h' : f n n <;> simp [h'] at h

/- Each row remembers a binary sequence. The second coordinate makes
uncountably many copies of every sequence. A countable union of finite
column exceptions cannot remove all copies of the alternating pattern
twisted by the column values. -/
theorem no_finite_exception_decomposition
    (row : Rows → Bool) (column : ℕ → Bool)
    (rowExceptions : Rows → Set ℕ) (columnExceptions : ℕ → Set Rows)
    (hr : ∀ a, (rowExceptions a).Finite) (hc : ∀ b, (columnExceptions b).Finite) :
    ∃ (a : Rows) (b : ℕ), b ∉ rowExceptions a ∧ a ∉ columnExceptions b ∧
      a.1 b ≠ Bool.xor (row a) (column b) := by
  classical
  let pattern : BinarySequences := fun n => Bool.xor (decide (n % 2 = 1)) (column n)
  let excluded : Set BinarySequences :=
    ⋃ b, (fun d : BinarySequences => (pattern, d)) ⁻¹' columnExceptions b
  have he : excluded.Countable := Set.countable_iUnion fun b =>
    ((hc b).preimage (fun _ _ _ _ h => (Prod.mk.inj h).2)).countable
  obtain ⟨d, hd⟩ : ∃ d, d ∉ excluded := by
    by_contra! h
    exact Set.not_countable_univ (he.mono fun x _ => h x)
  let a : Rows := (pattern, d)
  obtain ⟨N, hN⟩ := (hr a).bddAbove
  let b := 2 * (N + 1) + if row a then 0 else 1
  have hb : N < b := by
    dsimp [b]
    split <;> omega
  have hcol : a ∉ columnExceptions b := by
    intro h
    apply hd
    exact Set.mem_iUnion.mpr ⟨b, h⟩
  refine ⟨a, b, fun h => (not_lt_of_ge (hN h)) hb, hcol, ?_⟩
  have hpar : decide (b % 2 = 1) = !(row a) := by
    cases h : row a <;> simp [b, h]
  change Bool.xor (decide (b % 2 = 1)) (column b) ≠ _
  rw [hpar]
  cases row a <;> cases column b <;> decide

private theorem finite_exceptions {A : Type} [TopologicalSpace A] [DiscreteTopology A]
    (f : LocallyConstant (OnePoint A) Bool) :
    {a : A | f (OnePoint.some a) ≠ f OnePoint.infty}.Finite := by
  have h := (f.isLocallyConstant.isClopen_fiber (f OnePoint.infty)).2.mem_nhds
    (show OnePoint.infty ∈ {x | f x = f OnePoint.infty} from rfl)
  have h' : {a : A | f (OnePoint.some a) = f OnePoint.infty} ∈
      Filter.comap OnePoint.some (𝓝 (OnePoint.infty : OnePoint A)) :=
    Filter.preimage_mem_comap h
  rw [OnePoint.comap_coe_nhds_infty, coclosedCompact_eq_cocompact,
    cocompact_eq_cofinite, Filter.mem_cofinite] at h'
  exact h'

theorem transition_not_coboundary
    (rowSection : Rows → LocallyConstant ColumnCompactification Bool)
    (columnSection : ℕ → LocallyConstant RowCompactification Bool) :
    ∃ a b, a.1 b ≠ Bool.xor (rowSection a (OnePoint.some b)) (columnSection b (OnePoint.some a)) := by
  obtain ⟨a, b, ha, hb, hab⟩ := no_finite_exception_decomposition
    (fun a => rowSection a OnePoint.infty) (fun b => columnSection b OnePoint.infty)
    (fun a => {b | rowSection a (OnePoint.some b) ≠ rowSection a OnePoint.infty})
    (fun b => {a | columnSection b (OnePoint.some a) ≠ columnSection b OnePoint.infty})
    (fun a => finite_exceptions _) (fun b => finite_exceptions _)
  exact ⟨a, b, by
    rw [show rowSection a (OnePoint.some b) = rowSection a OnePoint.infty from not_ne_iff.mp ha,
      show columnSection b (OnePoint.some a) = columnSection b OnePoint.infty from not_ne_iff.mp hb]
    exact hab⟩

end StoneExample

namespace LocallyConstantSpectrum

variable {T : Type} [TopologicalSpace T]

abbrev LC := LocallyConstant T ℂ

private noncomputable def indicator (f : LC (T := T)) : LC (T := T) :=
  f * f.map Inv.inv

@[simp] private theorem indicator_apply (f : LC (T := T)) (x : T) :
    indicator f x = if f x = 0 then 0 else 1 := by
  classical
  change f x * (f x)⁻¹ = _
  split <;> simp_all

private theorem indicator_mem_iff (I : Ideal (LC (T := T))) (f : LC (T := T)) :
    indicator f ∈ I ↔ f ∈ I := by
  classical
  refine ⟨fun h => ?_, fun h => I.mul_mem_right _ h⟩
  have he : f * indicator f = f := by
    ext x
    change f x * indicator f x = f x
    by_cases hx : f x = 0 <;> simp [hx]
  rw [← he]
  exact I.mul_mem_left _ h

private theorem one_sub_indicator_mul_indicator (f : LC (T := T)) :
    (1 - indicator f) * indicator f = 0 := by
  ext x
  change (1 - indicator f x) * indicator f x = 0
  by_cases h : f x = 0 <;> simp [h]

noncomputable def evalPoint (x : T) : PrimeSpectrum (LC (T := T)) :=
  PrimeSpectrum.comap (LocallyConstant.evalRingHom x) ⟨⊥, Ideal.isPrime_bot⟩

@[simp] theorem mem_evalPoint (x : T) (f : LC (T := T)) :
    f ∈ (evalPoint x).asIdeal ↔ f x = 0 := by
  change f ∈ RingHom.ker (LocallyConstant.evalRingHom x) ↔ _
  exact RingHom.mem_ker

theorem evalPoint_surjective [CompactSpace T] : Function.Surjective (evalPoint (T := T)) := by
  classical
  intro p
  let s : p.asIdeal → Set T := fun g => {x | (g.1 : LC (T := T)) x = 0}
  have hclosed (g : p.asIdeal) : IsClosed (s g) :=
    (g.1.isLocallyConstant.isClopen_fiber 0).1
  have hd : Directed (· ⊇ ·) s := by
    intro g h
    let e := indicator g.1
    let d := indicator h.1
    have he : e ∈ p.asIdeal := (indicator_mem_iff _ _).2 g.2
    have hd : d ∈ p.asIdeal := (indicator_mem_iff _ _).2 h.2
    let k : p.asIdeal := ⟨e + d - e * d, p.asIdeal.sub_mem
      (p.asIdeal.add_mem he hd) (p.asIdeal.mul_mem_left _ hd)⟩
    refine ⟨k, ?_, ?_⟩
    · intro x hx
      change g.1 x = 0
      change indicator g.1 x + indicator h.1 x -
        indicator g.1 x * indicator h.1 x = 0 at hx
      by_contra! hn
      by_cases hh : h.1 x = 0 <;> simp [hn, hh] at hx
    · intro x hx
      change h.1 x = 0
      change indicator g.1 x + indicator h.1 x -
        indicator g.1 x * indicator h.1 x = 0 at hx
      by_contra! hn
      by_cases hg : g.1 x = 0 <;> simp [hn, hg] at hx
  have hne (g : p.asIdeal) : (s g).Nonempty := by
    by_contra h
    have hi : indicator g.1 = 1 := by
      ext x
      have hx : g.1 x ≠ 0 := fun hz => h ⟨x, hz⟩
      simp [hx]
    exact p.2.one_notMem (hi ▸ (indicator_mem_iff _ _).mpr g.2)
  let : Nonempty p.asIdeal := ⟨⟨0, p.asIdeal.zero_mem⟩⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    s hd hne (fun g => (hclosed g).isCompact) hclosed
  have hz (f : LC (T := T)) (hf : f ∈ p.asIdeal) : f x = 0 := Set.mem_iInter.mp hx ⟨f, hf⟩
  refine ⟨x, PrimeSpectrum.ext_iff.mpr (Ideal.ext fun f => ?_)⟩
  rw [mem_evalPoint]
  refine ⟨fun hf => ?_, hz f⟩
  by_contra! hn
  have he : indicator f ∉ p.asIdeal := fun h => hn ((indicator_mem_iff _ _).mp h)
  have hm := p.2.mem_or_mem (show (1 - indicator f) * indicator f ∈ p.asIdeal by
    rw [one_sub_indicator_mul_indicator]
    exact p.asIdeal.zero_mem)
  have hzero := hz _ (hm.resolve_right he)
  change 1 - indicator f x = 0 at hzero
  simp [hf] at hzero

theorem evalPoint_continuous : Continuous (evalPoint (T := T)) := by
  apply PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr
  rintro _ ⟨f, rfl⟩
  convert (f.isLocallyConstant.isClopen_fiber 0).1.isOpen_compl using 1
  ext x
  simp

private noncomputable def charFunction (U : Set T) (hU : IsClopen U) : LC (T := T) := by
  classical
  exact (LocallyConstant.ofIsClopen hU).map (fun n => if n = 0 then 1 else 0)

private theorem charFunction_ne_zero (U : Set T) (hU : IsClopen U) (x : T) :
    charFunction U hU x ≠ 0 ↔ x ∈ U := by
  classical
  by_cases hx : x ∈ U <;> simp [charFunction, LocallyConstant.ofIsClopen, hx]

theorem evalPoint_injective [TotallySeparatedSpace T] :
    Function.Injective (evalPoint (T := T)) := by
  intro x y h
  by_contra hne
  obtain ⟨U, hU, hx, hy⟩ := exists_isClopen_of_totally_separated hne
  have hx' := (charFunction_ne_zero U hU x).mpr hx
  have hy' := (not_iff_not.mpr (charFunction_ne_zero U hU y)).mpr hy
  apply hx'
  rw [← mem_evalPoint, h, mem_evalPoint]
  simpa using hy'

noncomputable def homeo [CompactSpace T] [T2Space T] [TotallyDisconnectedSpace T] :
    T ≃ₜ PrimeSpectrum (LC (T := T)) := by
  classical
  refine (Equiv.ofBijective _ ⟨evalPoint_injective, evalPoint_surjective⟩).toHomeomorphOfContinuousOpen
    evalPoint_continuous ?_
  intro U hU
  obtain ⟨ι, W, heq, hW⟩ := isTopologicalBasis_isClopen.open_eq_iUnion hU
  change IsOpen (evalPoint '' U)
  rw [heq, Set.image_iUnion]
  apply isOpen_iUnion
  intro i
  convert (PrimeSpectrum.isOpen_basicOpen (a := charFunction (W i) (hW i))) using 1
  ext p
  obtain ⟨x, rfl⟩ := evalPoint_surjective p
  simp only [Set.mem_image, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, mem_evalPoint,
    charFunction_ne_zero]
  exact ⟨fun ⟨y, hy, h⟩ => (evalPoint_injective h) ▸ hy, fun h => ⟨x, h, rfl⟩⟩

end LocallyConstantSpectrum

namespace ComplexPointTopology

variable {X : Scheme.{0}}

noncomputable def evaluate (f : X ⟶ ComplexSpec) (p : ComplexPoints f) : X := p.down.1 default

theorem evaluate_natural {Y : Scheme.{0}} {f : X ⟶ ComplexSpec} {g : Y ⟶ ComplexSpec}
    (a : X ⟶ Y) (h : a ≫ g = f) (p : ComplexPoints f) :
    evaluate g (pointsMap a h p) = a (evaluate f p) := rfl

private theorem affine_value {R : CommRingCat.{0}} (g : Spec R ⟶ ComplexSpec)
    (p : ComplexPoints g) (a : R) :
    (p.down.1.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom)
        ((Scheme.ΓSpecIso R).inv a) = Spec.preimage p.down.1 a := by
  have h := Scheme.ΓSpecIso_naturality (Spec.preimage p.down.1)
  rw [Spec.map_preimage] at h
  rw [← CommRingCat.comp_apply, h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

theorem evaluate_continuous_affine {R : CommRingCat.{0}} (g : Spec R ⟶ ComplexSpec) :
    @Continuous _ _ (affinePointTopology g) inferInstance (evaluate g) := by
  let := affinePointTopology g
  apply PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr
  rintro _ ⟨r, rfl⟩
  have h : Continuous (fun p : ComplexPoints g => Spec.preimage p.down.1 r) := by
    let a := fun r (p : ComplexPoints g) =>
      (p.down.1.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom)
        ((Scheme.ΓSpecIso R).inv r)
    have h' : @Continuous _ _ (affinePointTopology g)
        (TopologicalSpace.induced (a r) inferInstance) id :=
      continuous_iInf_rng.mp
        (show @Continuous _ _ (affinePointTopology g) (affinePointTopology g) id from continuous_id) r
    have h'' : Continuous (a r) := (continuous_induced_rng (f := a r) (g := id)).mp h'
    convert h'' using 1
    funext p
    exact (affine_value g p r).symm
  convert h.isOpen_preimage ({0}ᶜ : Set ℂ) isClosed_singleton.isOpen_compl using 1
  ext p
  change p.down.1 default ∈ PrimeSpectrum.basicOpen r ↔ _
  rw [← Spec.map_preimage p.down.1, Spec.map_apply]
  change _ ↔ Spec.preimage p.down.1 r ≠ 0
  change (Spec.preimage p.down.1 r ∉ (default : ComplexSpec).asIdeal) ↔ _
  rw [Scheme.default_asIdeal, Ideal.mem_bot]

theorem evaluate_continuous (f : X ⟶ ComplexSpec) :
    @Continuous _ _ (complexPointTopology f) inferInstance (evaluate f) := by
  unfold complexPointTopology
  apply continuous_iSup_dom.mpr; intro R
  apply continuous_iSup_dom.mpr; intro g
  apply continuous_iSup_dom.mpr; intro a
  apply continuous_iSup_dom.mpr; intro h
  let := affinePointTopology g
  exact continuous_coinduced_dom.mpr (a.continuous.comp (evaluate_continuous_affine g))

variable {T : Type} [TopologicalSpace T]

noncomputable abbrev structureMap (T : Type) [TopologicalSpace T] :
    Spec (CommRingCat.of (LocallyConstant T ℂ)) ⟶ ComplexSpec :=
  Spec.map (CommRingCat.ofHom LocallyConstant.constRingHom)

noncomputable def evalComplexPoint (t : T) : ComplexPoints (structureMap T) :=
  ⟨⟨Spec.map (CommRingCat.ofHom (LocallyConstant.evalRingHom t)), by
    rw [← Spec.map_comp]
    have h : CommRingCat.ofHom LocallyConstant.constRingHom ≫
        CommRingCat.ofHom (LocallyConstant.evalRingHom t) = 𝟙 (CommRingCat.of ℂ) := by
      ext1
      rfl
    rw [h, Spec.map_id]⟩⟩

theorem evaluate_evalComplexPoint (t : T) :
    evaluate (structureMap T) (evalComplexPoint t) = LocallyConstantSpectrum.evalPoint t := rfl

theorem evalComplexPoint_surjective [CompactSpace T] :
    Function.Surjective (evalComplexPoint (T := T)) := by
  intro p
  obtain ⟨t, ht⟩ := LocallyConstantSpectrum.evalPoint_surjective (evaluate _ p)
  refine ⟨t, ?_⟩
  apply ULift.ext
  apply Subtype.ext
  change Spec.map (CommRingCat.ofHom (LocallyConstant.evalRingHom t)) = p.down.1
  have hconst : CommRingCat.ofHom LocallyConstant.constRingHom ≫ Spec.preimage p.down.1 =
      𝟙 (CommRingCat.of ℂ) := by
    apply Spec.map_injective
    simpa [Spec.map_comp, structureMap] using p.down.2
  rw [← Spec.map_preimage p.down.1]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro f
  change f t = Spec.preimage p.down.1 f
  let g := Spec.preimage p.down.1
  have hc (z : ℂ) : g (LocallyConstant.const _ z) = z :=
    congrArg (fun a : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ => a z) hconst
  have hz : f - LocallyConstant.const _ (f t) ∈ (LocallyConstantSpectrum.evalPoint t).asIdeal := by
    rw [LocallyConstantSpectrum.mem_evalPoint]
    change f t - f t = 0
    exact sub_self _
  rw [ht] at hz
  change _ ∈ (p.down.1 default : PrimeSpectrum _).asIdeal at hz
  rw [← Spec.map_preimage p.down.1, Spec.map_apply] at hz
  change g (f - LocallyConstant.const _ (f t)) ∈ (default : ComplexSpec).asIdeal at hz
  rw [Scheme.default_asIdeal, Ideal.mem_bot, _root_.map_sub, hc] at hz
  exact (sub_eq_zero.mp hz).symm

theorem evalComplexPoint_continuous :
    @Continuous T _ _ (complexPointTopology (structureMap T)) evalComplexPoint := by
  have h₁ : @Continuous T _ _ (affinePointTopology (structureMap T)) evalComplexPoint := by
    apply continuous_iInf_rng.mpr
    intro r
    apply continuous_induced_rng.mpr
    change Continuous (fun t : T =>
      ((evalComplexPoint t).down.1.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom)
        ((Scheme.ΓSpecIso (CommRingCat.of (LocallyConstant T ℂ))).inv r))
    convert (r : LocallyConstant T ℂ).continuous using 1
    funext t
    rw [affine_value (structureMap T) (evalComplexPoint t) r]
    change Spec.preimage (Spec.map (CommRingCat.ofHom (LocallyConstant.evalRingHom t))) r = r t
    rw [Spec.preimage_map]
    rfl
  have h₂ : @Continuous _ _ (affinePointTopology (structureMap T))
      (complexPointTopology (structureMap T)) (pointsMap (𝟙 _) (Category.id_comp _)) := by
    apply continuous_iff_coinduced_le.mpr
    exact le_iSup_of_le (CommRingCat.of (LocallyConstant T ℂ))
      (le_iSup_of_le (structureMap T) (le_iSup_of_le (𝟙 _)
        (le_iSup (fun h : 𝟙 _ ≫ structureMap T = structureMap T =>
          TopologicalSpace.coinduced (pointsMap (𝟙 _) h) (affinePointTopology (structureMap T)))
          (Category.id_comp _))))
  convert h₂.comp h₁ using 1
  funext t
  apply ULift.ext
  apply Subtype.ext
  exact (Category.comp_id _).symm

end ComplexPointTopology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Topology TopologicalSpace

noncomputable section

namespace StoneGerms

variable {T : Type} [TopologicalSpace T]

abbrev ring (T : Type) [TopologicalSpace T] := CommRingCat.of (LocallyConstant T ℂ)

def restrict {U V : Set T} (h : V ⊆ U) : ring U ⟶ ring V :=
  CommRingCat.ofHom (LocallyConstant.comapRingHom
    ⟨Set.inclusion h, continuous_subtype_val.subtype_mk _⟩)

def constants (T : Type) [TopologicalSpace T] : CommRingCat.of ℂ ⟶ ring T :=
  CommRingCat.ofHom LocallyConstant.constRingHom

def restrictAmbient (U : Set T) : ring T ⟶ ring U :=
  CommRingCat.ofHom (LocallyConstant.comapRingHom ⟨Subtype.val, continuous_subtype_val⟩)

abbrev Neighborhood (x : T) := {U : Clopens T // x ∈ (U : Set T)}ᵒᵈ

abbrev carrier {x : T} (U : Neighborhood x) : Set T := (U.ofDual.1 : Set T)

abbrev point {x : T} (U : Neighborhood x) : carrier U := ⟨x, U.ofDual.2⟩

abbrev full (x : T) : Neighborhood x := OrderDual.toDual ⟨⊤, Set.mem_univ x⟩

instance (x : T) : IsFiltered (Neighborhood x) where
  nonempty := ⟨full x⟩
  cocone_objs U V := by
    let W : Neighborhood x := OrderDual.toDual ⟨U.ofDual.1 ⊓ V.ofDual.1, U.ofDual.2, V.ofDual.2⟩
    exact ⟨W, homOfLE (show carrier W ⊆ carrier U from fun _ h => h.1),
      homOfLE (show carrier W ⊆ carrier V from fun _ h => h.2), trivial⟩
  cocone_maps := fun _ _ _ _ => ⟨_, 𝟙 _, Subsingleton.elim _ _⟩

def system (x : T) : Neighborhood x ⥤ CommRingCat where
  obj U := ring (carrier U)
  map {U V} h := restrict (show carrier V ⊆ carrier U from leOfHom h)
  map_id U := by ext1; rfl
  map_comp f g := by ext1; rfl

def evCocone (x : T) : Cocone (system x) where
  pt := CommRingCat.of ℂ
  ι :=
    { app := fun U => CommRingCat.ofHom (LocallyConstant.evalRingHom (point U))
      naturality := by intros; ext1; rfl }

/- Evaluation at x exhibits ℂ as the filtered colimit over clopen
neighborhoods. Finite presentation then extends a lift of the point to a
lift over a neighborhood. -/
def evColimit [CompactSpace T] [T2Space T] [TotallyDisconnectedSpace T] (x : T) :
    IsColimit (evCocone x) := by
  letI := reflectsColimit_of_reflectsIsomorphisms (system x) (forget CommRingCat)
  apply isColimitOfReflects (forget CommRingCat)
  apply Types.FilteredColimit.isColimitOf
  · intro z
    exact ⟨full x, LocallyConstant.const _ z, rfl⟩
  · intro U V f g h
    change LocallyConstant (carrier U) ℂ at f
    change LocallyConstant (carrier V) ℂ at g
    change f (point U) = g (point V) at h
    let z := f (point U)
    let A : Set (carrier U) := {t | f t = z}
    let B : Set (carrier V) := {t | g t = z}
    have hA : IsOpen ((↑) '' A : Set T) :=
      (U.ofDual.1.isClopen.2.isOpenEmbedding_subtypeVal.isOpenMap _)
        (f.isLocallyConstant.isClopen_fiber z).2
    have hB : IsOpen ((↑) '' B : Set T) :=
      (V.ofDual.1.isClopen.2.isOpenEmbedding_subtypeVal.isOpenMap _)
        (g.isLocallyConstant.isClopen_fiber z).2
    have hx : x ∈ ((↑) '' A : Set T) ∩ ((↑) '' B : Set T) :=
      ⟨⟨point U, rfl, rfl⟩, ⟨point V, h.symm, rfl⟩⟩
    obtain ⟨W, hW, hxW, hsub⟩ := isTopologicalBasis_isClopen.exists_subset_of_mem_open hx (hA.inter hB)
    let i : Neighborhood x := OrderDual.toDual ⟨⟨W, hW⟩, hxW⟩
    have hiU : carrier i ⊆ carrier U := fun t ht => by
      obtain ⟨u, _, he⟩ := (hsub ht).1
      exact he ▸ u.2
    have hiV : carrier i ⊆ carrier V := fun t ht => by
      obtain ⟨v, _, he⟩ := (hsub ht).2
      exact he ▸ v.2
    refine ⟨i, homOfLE hiU, homOfLE hiV, ?_⟩
    apply LocallyConstant.ext
    intro t
    obtain ⟨u, hu, e₁⟩ := (hsub t.2).1
    obtain ⟨v, hv, e₂⟩ := (hsub t.2).2
    change f (Set.inclusion hiU t) = g (Set.inclusion hiV t)
    rw [show Set.inclusion hiU t = u from Subtype.ext e₁.symm,
      show Set.inclusion hiV t = v from Subtype.ext e₂.symm]
    exact hu.trans hv.symm

theorem extend_point [CompactSpace T] [T2Space T] [TotallyDisconnectedSpace T]
    (x : T) {S : CommRingCat.{0}} (f : ring T ⟶ S) (hf : f.hom.FinitePresentation)
    (g : S ⟶ CommRingCat.of ℂ)
    (hg : f ≫ g = CommRingCat.ofHom (LocallyConstant.evalRingHom x)) :
    ∃ (U : Neighborhood x) (g' : S ⟶ ring (carrier U)),
      f ≫ g' = restrictAmbient (carrier U) ∧
      g = g' ≫ (evCocone x).ι.app U := by
  let α : (Functor.const _).obj (ring T) ⟶ system x :=
    { app := fun U => restrictAmbient (carrier U)
      naturality := by intros; ext1; rfl }
  exact RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit _
    (system x) α f (evCocone x) (evColimit x) hf g (fun i => hg)

theorem restrictAmbient_open (U : Set T) (hU : IsClopen U) :
    IsOpenImmersion (Spec.map (restrictAmbient U)) := by
  classical
  apply (isOpenImmersion_SpecMap_iff_of_surjective _ ?_).2
  · let e : LocallyConstant T ℂ :=
      (LocallyConstant.ofIsClopen hU).map (fun n => if n = 0 then 0 else 1)
    have he (t : T) : e t = if t ∈ U then 0 else 1 := by
      by_cases h : t ∈ U <;> simp [e, LocallyConstant.ofIsClopen, h]
    refine ⟨e, ?_, ?_⟩
    · apply LocallyConstant.ext
      intro t
      change e t * e t = e t
      rw [he]
      split <;> simp
    · ext f
      rw [RingHom.mem_ker, Ideal.mem_span_singleton']
      refine ⟨fun hf => ⟨f, ?_⟩, ?_⟩
      · apply LocallyConstant.ext
        intro t
        change f t * e t = f t
        rw [he]
        split
        · rename_i ht
          have hz : f t = 0 := congrArg (fun k : LocallyConstant U ℂ => k ⟨t, ht⟩) hf
          simp [hz]
        · simp
      · rintro ⟨k, rfl⟩
        apply LocallyConstant.ext
        intro t
        change k t * e t = 0
        simp [he, t.2]
  · intro f
    let F := LocallyConstant.piecewise hU.1 hU.2.isClosed_compl
      (Set.union_compl_self U) f (0 : LocallyConstant (Uᶜ : Set T) ℂ)
      (fun t ht => (ht.2 ht.1).elim)
    refine ⟨F, ?_⟩
    apply LocallyConstant.ext
    intro t
    exact LocallyConstant.piecewise_apply_left hU.1 hU.2.isClosed_compl
      (Set.union_compl_self U) f (0 : LocallyConstant (Uᶜ : Set T) ℂ)
      (fun t ht => (ht.2 ht.1).elim) (t : T) t.2

abbrev evalMorph (x : T) : OMA.S_mo_316580.ComplexSpec ⟶ Spec (ring T) :=
  Spec.map (CommRingCat.ofHom (LocallyConstant.evalRingHom x))

theorem etale_locally_open [CompactSpace T] [T2Space T] [TotallyDisconnectedSpace T]
    {Y : Scheme.{0}} (p : Y ⟶ Spec (ring T)) [Etale p]
    (x : T) (y : Y) (hy : p y = evalMorph x default) :
    ∃ (U : Neighborhood x) (k : Spec (ring (carrier U)) ⟶ Y),
      IsOpenImmersion k ∧ k ≫ p = Spec.map (restrictAmbient (carrier U)) ∧
      k (evalMorph (point U) default) = y := by
  obtain ⟨i, z, hz⟩ := Y.affineCover.exists_eq y
  let a := Y.affineCover.f i
  have haz : a z = y := hz
  obtain ⟨l, hl, hlz⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (a ≫ p) (evalMorph x) z
    (by change p (a z) = _; rw [haz, hy])
  let R := Y.affineCover.X i
  let g := Spec.preimage (l ≫ R.isoSpec.hom)
  let f := Spec.preimage (R.isoSpec.inv ≫ a ≫ p)
  have hf : f.hom.FinitePresentation := by
    rw [← LocallyOfFinitePresentation.SpecMap_iff, Spec.map_preimage]
    infer_instance
  have hg : f ≫ g = CommRingCat.ofHom (LocallyConstant.evalRingHom x) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
    simpa [Category.assoc] using hl
  obtain ⟨U, g', hfg', hg'⟩ := extend_point x f hf g hg
  let k := Spec.map g' ≫ R.isoSpec.inv ≫ a
  have hk : k ≫ p = Spec.map (restrictAmbient (carrier U)) := by
    have h := congrArg Spec.map hfg'
    rw [Spec.map_comp, Spec.map_preimage] at h
    simpa [k, Category.assoc] using h
  have hkpoint : evalMorph (point U) ≫ k = l ≫ a := by
    have h : l ≫ R.isoSpec.hom = evalMorph (point U) ≫ Spec.map g' := by
      have h' := congrArg Spec.map hg'
      change Spec.map g = Spec.map (g' ≫ CommRingCat.ofHom
        (LocallyConstant.evalRingHom (point U))) at h'
      rw [Spec.map_comp] at h'
      simpa only [g, Spec.map_preimage] using h'
    dsimp only [k]
    rw [← Category.assoc, ← h]
    simp [Category.assoc]
  have : MorphismProperty.HasOfPostcompProperty @IsOpenImmersion.{0} @Etale.{0} :=
    MorphismProperty.hasOfPostcompProperty_iff_le_diagonal.2
      (fun _ _ g hg => by
        let : Etale g := hg
        change IsOpenImmersion (pullback.diagonal g)
        infer_instance)
  have hki : IsOpenImmersion k :=
    MorphismProperty.of_postcomp (W := @IsOpenImmersion) (W' := @Etale) k p inferInstance
      (hk.symm ▸ restrictAmbient_open _ U.ofDual.1.isClopen)
  refine ⟨U, k, hki, hk, ?_⟩
  exact (congrArg (fun q : OMA.S_mo_316580.ComplexSpec ⟶ Y => q default) hkpoint).trans
    (show a (l default) = y by rw [hlz, haz])

end StoneGerms

namespace ComplexPointTopology

structure ChartAt {X : Scheme.{0}} (f : X ⟶ ComplexSpec) (x : X) where
  T : Type
  [topology : TopologicalSpace T]
  [compact : CompactSpace T]
  [hausdorff : T2Space T]
  [disconnected : TotallyDisconnectedSpace T]
  a : Spec (StoneGerms.ring T) ⟶ X
  [openImmersion : IsOpenImmersion a]
  over_base : a ≫ f = structureMap T
  t : T
  at_point : a (LocallyConstantSpectrum.evalPoint t) = x

instance {X : Scheme.{0}} {f : X ⟶ ComplexSpec} {x : X} (c : ChartAt f x) :
    TopologicalSpace c.T := c.topology

instance {X : Scheme.{0}} {f : X ⟶ ComplexSpec} {x : X} (c : ChartAt f x) :
    CompactSpace c.T := c.compact

instance {X : Scheme.{0}} {f : X ⟶ ComplexSpec} {x : X} (c : ChartAt f x) :
    T2Space c.T := c.hausdorff

instance {X : Scheme.{0}} {f : X ⟶ ComplexSpec} {x : X} (c : ChartAt f x) :
    TotallyDisconnectedSpace c.T := c.disconnected

instance {X : Scheme.{0}} {f : X ⟶ ComplexSpec} {x : X} (c : ChartAt f x) :
    IsOpenImmersion c.a := c.openImmersion

def LocallyStone {X : Scheme.{0}} (f : X ⟶ ComplexSpec) :=
  ∀ x : X, Nonempty (ChartAt f x)

private theorem chartLift {X : Scheme.{0}} {f : X ⟶ ComplexSpec} {x : X}
    (p : ComplexPoints f) (h : evaluate f p = x) (c : ChartAt f x) :
    pointsMap c.a c.over_base (evalComplexPoint c.t) = p := by
  have hr : Set.range p.down.1 ⊆ Set.range c.a := by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z (default : ComplexSpec)]
    exact ⟨_, c.at_point.trans h.symm⟩
  let b := IsOpenImmersion.lift c.a p.down.1 hr
  have hb : b ≫ c.a = p.down.1 := IsOpenImmersion.lift_fac ..
  have hbase : b ≫ structureMap c.T = 𝟙 ComplexSpec := by
    rw [← c.over_base, ← Category.assoc, hb, p.down.2]
  let q : ComplexPoints (structureMap c.T) := ⟨⟨b, hbase⟩⟩
  obtain ⟨t, ht⟩ := evalComplexPoint_surjective q
  have he : pointsMap c.a c.over_base (evalComplexPoint t) = p := by
    rw [ht]
    apply ULift.ext
    exact Subtype.ext hb
  have htt : t = c.t := by
    apply LocallyConstantSpectrum.evalPoint_injective
    apply c.a.injective
    calc
      _ = evaluate f (pointsMap c.a c.over_base (evalComplexPoint t)) := rfl
      _ = x := (congrArg (evaluate f) he).trans h
      _ = _ := c.at_point.symm
  exact htt ▸ he

theorem evaluate_injective_of_locallyStone {X : Scheme.{0}} {f : X ⟶ ComplexSpec}
    (hf : LocallyStone f) : Function.Injective (evaluate f) := by
  intro p q h
  obtain ⟨c⟩ := hf (evaluate f p)
  exact (chartLift p rfl c).symm.trans (chartLift q h.symm c)

def evaluateHomeo {X : Scheme.{0}} {f : X ⟶ ComplexSpec} (hf : LocallyStone f) :
    @Homeomorph (ComplexPoints f) X (complexPointTopology f) inferInstance := by
  letI := complexPointTopology f
  have hinj := evaluate_injective_of_locallyStone hf
  have hsurj : Function.Surjective (evaluate f) := fun x => by
    obtain ⟨c⟩ := hf x
    exact ⟨pointsMap c.a c.over_base (evalComplexPoint c.t), c.at_point⟩
  refine (Equiv.ofBijective _ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen
    (evaluate_continuous f) ?_
  intro P hP
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨p, hp, rfl⟩
  obtain ⟨c⟩ := hf (evaluate f p)
  let s := pointsMap c.a c.over_base ∘ evalComplexPoint (T := c.T)
  let H := LocallyConstantSpectrum.homeo (T := c.T)
  let := complexPointTopology (structureMap c.T)
  have hmap : @Continuous _ _ (complexPointTopology (structureMap c.T))
      (complexPointTopology f) (pointsMap c.a c.over_base) := by
    let r : Over.mk (structureMap c.T) ⟶ Over.mk f := Over.homMk c.a c.over_base
    exact (complexSpaces.map r).hom.continuous
  have hs : Continuous s := hmap.comp evalComplexPoint_continuous
  have hO : IsOpen (c.a '' (H '' (s ⁻¹' P))) :=
    c.a.isOpenEmbedding.isOpenMap _ (H.isOpenMap _ (hs.isOpen_preimage _ hP))
  apply Filter.mem_of_superset (hO.mem_nhds ?_) ?_
  · refine ⟨H c.t, ⟨c.t, ?_, rfl⟩, c.at_point⟩
    change s c.t ∈ P
    rwa [show s c.t = p from hinj c.at_point]
  · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨s t, ht, rfl⟩

theorem locallyStone_etale {X Y : Scheme.{0}} {f : X ⟶ ComplexSpec} (hf : LocallyStone f)
    (p : Y ⟶ X) [Etale p] : LocallyStone (p ≫ f) := by
  intro y
  obtain ⟨c⟩ := hf (p y)
  obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := c.a)
    y (LocallyConstantSpectrum.evalPoint c.t) c.at_point.symm
  obtain ⟨U, k, hk₁, hk₂, hk₃⟩ := StoneGerms.etale_locally_open (pullback.snd p c.a) c.t z hz₂
  let : IsOpenImmersion k := hk₁
  let : CompactSpace (StoneGerms.carrier U) := isCompact_iff_compactSpace.mp U.ofDual.1.isClopen.1.isCompact
  refine ⟨{ T := StoneGerms.carrier U
            a := k ≫ pullback.fst p c.a
            over_base := ?_
            t := StoneGerms.point U
            at_point := ?_ }⟩
  · rw [Category.assoc, ← Category.assoc (pullback.fst p c.a), pullback.condition,
      Category.assoc, c.over_base, ← Category.assoc k, hk₂, ← Spec.map_comp]
    congr 1
  · change pullback.fst p c.a (k (StoneGerms.evalMorph (StoneGerms.point U) default)) = y
    rw [hk₃, hz₁]

theorem etale_stone_chart {X Y : Scheme.{0}} {f : X ⟶ ComplexSpec} (hf : LocallyStone f)
    (p : Y ⟶ X) [Etale p] (y : Y) :
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : CompactSpace T) (_ : T2Space T)
      (_ : TotallyDisconnectedSpace T) (a : Spec (StoneGerms.ring T) ⟶ Y),
      IsOpenImmersion a ∧ IsOpenImmersion (a ≫ p) ∧ y ∈ Set.range a := by
  obtain ⟨c⟩ := hf (p y)
  obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := c.a)
    y (LocallyConstantSpectrum.evalPoint c.t) c.at_point.symm
  obtain ⟨U, k, hk₁, hk₂, hk₃⟩ := StoneGerms.etale_locally_open (pullback.snd p c.a) c.t z hz₂
  let : IsOpenImmersion k := hk₁
  let : CompactSpace (StoneGerms.carrier U) :=
    isCompact_iff_compactSpace.mp U.ofDual.1.isClopen.1.isCompact
  let a := k ≫ pullback.fst p c.a
  refine ⟨StoneGerms.carrier U, inferInstance, inferInstance, inferInstance, inferInstance,
    a, inferInstance, ?_, StoneGerms.evalMorph (StoneGerms.point U) default, ?_⟩
  · have h : a ≫ p = Spec.map (StoneGerms.restrictAmbient (StoneGerms.carrier U)) ≫ c.a := by
      dsimp only [a]
      rw [Category.assoc, pullback.condition, ← Category.assoc, hk₂]
    rw [h]
    let := StoneGerms.restrictAmbient_open _ U.ofDual.1.isClopen
    infer_instance
  · change pullback.fst p c.a (k (StoneGerms.evalMorph (StoneGerms.point U) default)) = y
    rw [hk₃, hz₁]

theorem etale_hom_ext_of_apply {X Y Z : Scheme.{0}} {f : X ⟶ ComplexSpec}
    (hf : LocallyStone f) (p : Y ⟶ X) [Etale p] (a b : Z ⟶ Y)
    (hab : a ≫ p = b ≫ p) (hpoints : ∀ z : Z, a z = b z) : a = b := by
  apply Scheme.hom_ext_of_forall a b
  intro z
  obtain ⟨T, hT, hC, h₂, hD, c, hc, hcp, hz⟩ := etale_stone_chart hf p (a z)
  let : IsOpenImmersion c := hc
  let : IsOpenImmersion (c ≫ p) := hcp
  let O : Z.Opens := a ⁻¹ᵁ c.opensRange
  have hr₁ : Set.range (O.ι ≫ a) ⊆ Set.range c := by
    rintro _ ⟨x, rfl⟩
    exact x.2
  have hr₂ : Set.range (O.ι ≫ b) ⊆ Set.range c := by
    rintro _ ⟨x, rfl⟩
    change b (O.ι x) ∈ Set.range c
    rw [← hpoints]
    exact x.2
  let a' := IsOpenImmersion.lift c (O.ι ≫ a) hr₁
  let b' := IsOpenImmersion.lift c (O.ι ≫ b) hr₂
  have ha' : a' ≫ c = O.ι ≫ a := IsOpenImmersion.lift_fac ..
  have hb' : b' ≫ c = O.ι ≫ b := IsOpenImmersion.lift_fac ..
  have he : a' = b' := by
    apply (cancel_mono (c ≫ p)).mp
    calc
      a' ≫ (c ≫ p) = O.ι ≫ (a ≫ p) := by rw [← Category.assoc, ha', Category.assoc]
      _ = O.ι ≫ (b ≫ p) := by rw [hab]
      _ = b' ≫ (c ≫ p) := by rw [← Category.assoc b', hb', Category.assoc]
  exact ⟨O, hz, ha'.symm.trans (he ▸ hb')⟩

theorem local_lift_of_continuous {X Y Z : Scheme.{0}} {f : X ⟶ ComplexSpec}
    (hf : LocallyStone f) (p : Y ⟶ X) [Etale p] (q : Z ⟶ X)
    (u : Z → Y) (hu : Continuous u) (hover : ∀ z : Z, p (u z) = q z) (z : Z) :
    ∃ (O : Z.Opens) (a : O.toScheme ⟶ Y), z ∈ O ∧ a ≫ p = O.ι ≫ q ∧
      ∀ w : O.toScheme, a w = u (O.ι w) := by
  obtain ⟨T, hT, hC, h₂, hD, c, hc, hcp, hz⟩ := etale_stone_chart hf p (u z)
  let : IsOpenImmersion c := hc
  let : IsOpenImmersion (c ≫ p) := hcp
  let O : Z.Opens := ⟨u ⁻¹' Set.range c,
    hu.isOpen_preimage _ (c.isOpenEmbedding.isOpen_range)⟩
  have hr : Set.range (O.ι ≫ q) ⊆ Set.range (c ≫ p) := by
    rintro _ ⟨w, rfl⟩
    have hw : u (O.ι w) ∈ Set.range c := w.2
    obtain ⟨v, hv⟩ := hw
    exact ⟨v, by change p (c v) = q (O.ι w); rw [hv, hover]⟩
  let l := IsOpenImmersion.lift (c ≫ p) (O.ι ≫ q) hr
  have hl : l ≫ (c ≫ p) = O.ι ≫ q := IsOpenImmersion.lift_fac ..
  refine ⟨O, l ≫ c, hz, (Category.assoc _ _ _).trans hl, ?_⟩
  intro w
  have hw : u (O.ι w) ∈ Set.range c := w.2
  obtain ⟨v, hv⟩ := hw
  change c (l w) = u (O.ι w)
  rw [← hv]
  congr 1
  apply (c ≫ p).injective
  change (l ≫ (c ≫ p)) w = p (c v)
  rw [hl]
  change q (O.ι w) = p (c v)
  rw [hv, hover]

theorem lift_of_continuous {X Y Z : Scheme.{0}} {f : X ⟶ ComplexSpec}
    (hf : LocallyStone f) (p : Y ⟶ X) [Etale p] (q : Z ⟶ X)
    (u : Z → Y) (hu : Continuous u) (hover : ∀ z : Z, p (u z) = q z) :
    ∃ a : Z ⟶ Y, a ≫ p = q ∧ ∀ z : Z, a z = u z := by
  choose O a hO ha hap using local_lift_of_continuous hf p q u hu hover
  let C : Z.OpenCover := {
    I₀ := Z
    X z := (O z).toScheme
    f z := (O z).ι
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      exact ⟨fun z => ⟨z, ⟨⟨z, hO z⟩, rfl⟩⟩, inferInstance⟩ }
  have hC : ∀ x y : C.I₀,
      pullback.fst (C.f x) (C.f y) ≫ a x = pullback.snd (C.f x) (C.f y) ≫ a y := by
    intro x y
    apply etale_hom_ext_of_apply hf p
    · rw [Category.assoc, Category.assoc, ha, ha, ← Category.assoc, ← Category.assoc,
        pullback.condition]
    · intro z
      simp only [Scheme.Hom.comp_apply, hap]
      congr 1
      exact congrArg (fun g : pullback (C.f x) (C.f y) ⟶ Z => g z) pullback.condition
  let g := C.glueMorphisms a hC
  have hglue (z : Z) : (O z).ι ≫ g = a z := C.ι_glueMorphisms a hC z
  refine ⟨g, C.hom_ext _ _ (fun z => ?_), fun z => ?_⟩
  · change (O z).ι ≫ (g ≫ p) = (O z).ι ≫ q
    rw [← Category.assoc, hglue, ha]
  · let w : (O z).toScheme := ⟨z, hO z⟩
    calc
      g z = ((O z).ι ≫ g) w := rfl
      _ = a z w := by rw [hglue]
      _ = u z := hap z w

end ComplexPointTopology

namespace StoneExample

local instance : TopologicalSpace Rows := ⊥
local instance : DiscreteTopology Rows := ⟨rfl⟩

private theorem singleton_coe_clopen {A : Type} [TopologicalSpace A] [DiscreteTopology A]
    (a : A) : IsClopen ({(a : OnePoint A)} : Set (OnePoint A)) := by
  refine ⟨isClosed_singleton, ?_⟩
  rw [← Set.image_singleton]
  exact OnePoint.isOpen_image_coe.mpr (isOpen_discrete _)

local instance {A : Type} [TopologicalSpace A] [DiscreteTopology A] :
    TotallySeparatedSpace (OnePoint A) := by
  apply totallySeparatedSpace_iff_exists_isClopen.mpr
  intro x y h
  cases x with
  | coe a => exact ⟨{(a : OnePoint A)}, singleton_coe_clopen a, rfl, fun e => h e.symm⟩
  | infty =>
    cases y with
    | infty => exact (h rfl).elim
    | coe b =>
      exact ⟨{(b : OnePoint A)}ᶜ, (singleton_coe_clopen b).compl, by simp, by simp⟩

abbrev chartScheme := Spec (StoneGerms.ring Chart)

local instance : T2Space chartScheme := (LocallyConstantSpectrum.homeo (T := Chart)).t2Space

def missingPoint : chartScheme :=
  LocallyConstantSpectrum.evalPoint (OnePoint.infty, OnePoint.infty)

def overlap : chartScheme.Opens := ⟨{missingPoint}ᶜ, isClosed_singleton.isOpen_compl⟩

abbrev doubledStone := pushout overlap.ι overlap.ι

def doubledStoneBase : doubledStone ⟶ ComplexSpec :=
  pushout.desc (ComplexPointTopology.structureMap Chart) (ComplexPointTopology.structureMap Chart) rfl

theorem doubledStone_locallyStone : ComplexPointTopology.LocallyStone doubledStoneBase := by
  intro x
  let F := span overlap.ι overlap.ι
  obtain ⟨i, y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F x
  have h : ∃ a : chartScheme ⟶ doubledStone,
      IsOpenImmersion a ∧ a ≫ doubledStoneBase = ComplexPointTopology.structureMap Chart ∧ x ∈ Set.range a := by
    have hleft : IsOpenImmersion (pushout.inl overlap.ι overlap.ι) :=
      inferInstanceAs (IsOpenImmersion (colimit.ι (span overlap.ι overlap.ι) WalkingSpan.left))
    have hright : IsOpenImmersion (pushout.inr overlap.ι overlap.ι) :=
      inferInstanceAs (IsOpenImmersion (colimit.ι (span overlap.ι overlap.ι) WalkingSpan.right))
    cases i with
    | none =>
      change overlap.toScheme at y
      refine ⟨pushout.inl _ _, hleft, pushout.inl_desc .., overlap.ι y, ?_⟩
      rw [← Scheme.Hom.comp_apply]
      exact (congrArg (fun g : overlap.toScheme ⟶ doubledStone => g y)
        (colimit.w F WalkingSpan.Hom.fst)).trans hy
    | some j =>
      cases j
      · exact ⟨pushout.inl _ _, hleft, pushout.inl_desc .., y, hy⟩
      · exact ⟨pushout.inr _ _, hright, pushout.inr_desc .., y, hy⟩
  obtain ⟨a, ha, hb, b, hbx⟩ := h
  obtain ⟨t, rfl⟩ := LocallyConstantSpectrum.evalPoint_surjective b
  exact ⟨{ T := Chart, a := a, over_base := hb, t := t, at_point := hbx }⟩

end StoneExample

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace CategoryTheory.Functor
open OMA.S_mo_316580

noncomputable section

namespace AnalyticSite

abbrev space {X : Scheme.{0}} (f : X ⟶ ComplexSpec) :=
  complexSpace (Over.mk f)

def pointsOver {X : Scheme.{0}} (f : X ⟶ ComplexSpec) :
    X.Etale ⥤ Over (space f) :=
  Scheme.Etale.forget X ⋙ Over.iteratedSliceBackward (Over.mk f) ⋙ Over.post complexSpaces

/- On the full and faithful image of the étale objects, the Kan extension
recovers the original presheaf. The open subsets lie in that image and
form a dense subsite, so the specified analytic pullback is an equivalence. -/
def restrictionPresheafIso {X : Scheme.{0}} (f : X ⟶ ComplexSpec)
    (i : Opens (space f) ⥤ X.Etale) (e : i ⋙ pointsOver f ≅ opensOver (space f))
    [(pointsOver f).Full] [(pointsOver f).Faithful] :
    (Functor.whiskeringLeft _ _ AddCommGrpCat.{1}).obj i.op ≅
      (pointsOver f).op.lan ⋙
        (Functor.whiskeringLeft _ _ AddCommGrpCat.{1}).obj (opensOver (space f)).op :=
  NatIso.ofComponents (fun P =>
    isoWhiskerLeft i.op (asIso ((pointsOver f).op.lanUnit.app P)) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight (NatIso.op e).symm _) (by
        intro P Q g
        apply NatTrans.ext
        funext U
        have h := congr_app ((pointsOver f).op.lanUnit.naturality g) (i.op.obj U)
        have h' := ((pointsOver f).op.lan.map g).naturality ((NatIso.op e).symm.hom.app U)
        dsimp at h h' ⊢
        simp only [Category.id_comp, Category.assoc] at h ⊢
        rw [← Category.assoc, h, Category.assoc, h'])

def restrictionIso {X : Scheme.{0}} {f : X ⟶ ComplexSpec}
    (i : Opens (space f) ⥤ X.Etale) (e : i ⋙ pointsOver f ≅ opensOver (space f))
    [(pointsOver f).Full] [(pointsOver f).Faithful]
    [i.IsDenseSubsite (Opens.grothendieckTopology (space f)) X.smallEtaleTopology] :
    (Functor.IsDenseSubsite.sheafEquiv
      (Opens.grothendieckTopology (space f)) X.smallEtaleTopology i AddCommGrpCat.{1}).inverse ≅
        analyticPullback f := by
  let J := Opens.grothendieckTopology (space f)
  let K := X.smallEtaleTopology
  let S := Functor.IsDenseSubsite.sheafEquiv J K i AddCommGrpCat.{1}
  exact isoWhiskerLeft S.inverse (sheafificationNatIso J AddCommGrpCat.{1}) ≪≫
    isoWhiskerRight (i.sheafPushforwardContinuousCompSheafToPresheafIso AddCommGrpCat.{1} J K)
      (presheafToSheaf J AddCommGrpCat.{1}) ≪≫
    (Functor.associator _ _ _) ≪≫
    isoWhiskerLeft (sheafToPresheaf K AddCommGrpCat.{1})
      (isoWhiskerRight (restrictionPresheafIso f i e) (presheafToSheaf J AddCommGrpCat.{1}) ≪≫
        Functor.associator _ _ _)

theorem comparison_of_dense_opens {X : Scheme.{0}} {f : X ⟶ ComplexSpec}
    (i : Opens (space f) ⥤ X.Etale) (e : i ⋙ pointsOver f ≅ opensOver (space f))
    [(pointsOver f).Full] [(pointsOver f).Faithful]
    [i.IsDenseSubsite (Opens.grothendieckTopology (space f)) X.smallEtaleTopology]
    (hterminal : IsTerminal (i.obj ⊤)) (F : EtaleAb X) : AnalyticComparison f F := by
  let J := Opens.grothendieckTopology (space f)
  let K := X.smallEtaleTopology
  let : (analyticPullback f).IsEquivalence :=
    Functor.isEquivalence_of_iso (restrictionIso i e)
  let : (analyticPullback f).Additive := (analyticPullback f).additive_of_preserves_binary_products
  let z := AddCommGrpCat.of (ULift.{1, 0} ℤ)
  let htop : IsTerminal (⊤ : Opens (space f)) := isTerminalTop
  let b : constantIntegers J ≅ (analyticPullback f).obj (constantIntegers K) :=
    (equivCommuteConstant' J AddCommGrpCat.{1} K i htop hterminal).app z ≪≫
      (restrictionIso i e).app _
  refine ⟨inferInstance, inferInstance, inferInstance, b, ?_⟩
  let : HasExt.{2} (EtaleAb X) := HasExt.standard _
  let : HasExt.{2} (AnalyticAb f) := HasExt.standard _
  let : EnoughInjectives (EtaleAb X) :=
    EnoughInjectives.of_equivalence (analyticPullback f)
  intro n
  apply Function.Bijective.comp _ ((analyticPullback f).mapExt_bijective_of_preservesInjectiveObjects _ _ n)
  let G := (analyticPullback f).obj F
  let g := (Abelian.Ext.mk₀ b.hom).precomp G (Nat.zero_add n)
  let h := (Abelian.Ext.mk₀ b.inv).precomp G (Nat.zero_add n)
  have hl : Function.LeftInverse h g := by
    intro a
    change (Abelian.Ext.mk₀ b.inv).comp
      ((Abelian.Ext.mk₀ b.hom).comp a (Nat.zero_add n)) (Nat.zero_add n) = a
    rw [Abelian.Ext.mk₀_comp_mk₀_assoc, b.inv_hom_id, Abelian.Ext.mk₀_id_comp]
  have hr : Function.RightInverse h g := by
    intro a
    change (Abelian.Ext.mk₀ b.hom).comp
      ((Abelian.Ext.mk₀ b.inv).comp a (Nat.zero_add n)) (Nat.zero_add n) = a
    rw [Abelian.Ext.mk₀_comp_mk₀_assoc, b.hom_inv_id, Abelian.Ext.mk₀_id_comp]
  exact ⟨hl.injective, hr.surjective⟩

end AnalyticSite


namespace AnalyticSite

open TopologicalSpace
open ComplexPointTopology

variable {X : Scheme.{0}} {f : X ⟶ ComplexSpec}

def pointHomeo (hf : LocallyStone f) : space f ≃ₜ X := evaluateHomeo hf

theorem pointsFull (hf : LocallyStone f) : (pointsOver f).Full where
  map_surjective {Y Z} a := by
    let eY : ((pointsOver f).obj Y).left ≃ₜ Y.left := pointHomeo (locallyStone_etale hf Y.hom)
    let eZ : ((pointsOver f).obj Z).left ≃ₜ Z.left := pointHomeo (locallyStone_etale hf Z.hom)
    let u : Y.left → Z.left := eZ ∘ a.left ∘ eY.symm
    have hu : Continuous u := eZ.continuous.comp (a.left.hom.continuous.comp eY.symm.continuous)
    have hbase (y : Y.left) : Z.hom (u y) = Y.hom y := by
      have h := congrArg (fun b : ((pointsOver f).obj Y).left ⟶ space f => b (eY.symm y))
        (Over.w a)
      change pointsMap Z.hom rfl (a.left (eY.symm y)) = pointsMap Y.hom rfl (eY.symm y) at h
      have h' := congrArg (evaluate f) h
      change Z.hom (u y) = Y.hom (eY (eY.symm y)) at h'
      simpa only [eY.apply_symm_apply] using h'
    obtain ⟨g, hg, hp⟩ := lift_of_continuous hf Z.hom Y.hom u hu hbase
    let m : Y ⟶ Z := MorphismProperty.Over.homMk g hg
    refine ⟨m, ?_⟩
    apply CommaMorphism.ext
    · apply TopCat.ext
      intro p
      apply eZ.injective
      change g (eY p) = eZ (a.left p)
      rw [hp]
      simp [u]
    · exact Subsingleton.elim _ _

theorem pointsFaithful (hf : LocallyStone f) : (pointsOver f).Faithful where
  map_injective {Y Z} a b hab := by
    apply MorphismProperty.Over.Hom.ext
    apply etale_hom_ext_of_apply hf Z.hom
    · exact (MorphismProperty.Over.w a).trans (MorphismProperty.Over.w b).symm
    · intro y
      change a.left y = b.left y
      let e : ((pointsOver f).obj Y).left ≃ₜ Y.left := pointHomeo (locallyStone_etale hf Y.hom)
      have h := congrArg (fun k : (pointsOver f).obj Y ⟶ (pointsOver f).obj Z =>
        evaluate (Z.hom ≫ f) (k.left (e.symm y))) hab
      change a.left (e (e.symm y)) = b.left (e (e.symm y)) at h
      simpa only [e.apply_symm_apply] using h

def baseOpen (hf : LocallyStone f) (U : Opens (space f)) : X.Opens :=
  ⟨(pointHomeo hf).symm ⁻¹' U, U.isOpen.preimage (pointHomeo hf).symm.continuous⟩

theorem baseOpen_mono (hf : LocallyStone f) {U V : Opens (space f)} (h : U ≤ V) :
    baseOpen hf U ≤ baseOpen hf V := fun _ hx => h hx

def openEtale (hf : LocallyStone f) : Opens (space f) ⥤ X.Etale where
  obj U := Scheme.Etale.mk (baseOpen hf U).ι
  map h := MorphismProperty.Over.homMk
    (X.homOfLE (baseOpen_mono hf (leOfHom h)))
    (Scheme.homOfLE_ι _ _)
  map_id U := by
    apply MorphismProperty.Over.Hom.ext
    exact Scheme.homOfLE_rfl _ _
  map_comp a b := by
    apply MorphismProperty.Over.Hom.ext
    exact (Scheme.homOfLE_homOfLE X (baseOpen_mono hf (leOfHom a))
      (baseOpen_mono hf (leOfHom b))).symm

def openIso (hf : LocallyStone f) : openEtale hf ⋙ pointsOver f ≅ opensOver (space f) := by
  let e := pointHomeo hf
  have h (U : Opens (space f)) : ((baseOpen hf U : X.Opens) : Set X) = e '' (U : Set (space f)) := by
    ext x
    constructor
    · intro hx
      exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
    · rintro ⟨p, hp, rfl⟩
      change e.symm (e p) ∈ U
      rw [e.symm_apply_apply]
      exact hp
  let E (U : Opens (space f)) :
      ((openEtale hf ⋙ pointsOver f).obj U).left ≃ₜ (opensOver (space f) |>.obj U).left :=
    (pointHomeo (locallyStone_etale hf (baseOpen hf U).ι)).trans
      ((Homeomorph.setCongr (h U)).trans (e.image (U : Set (space f))).symm)
  have he (U : Opens (space f)) (p : ((openEtale hf ⋙ pointsOver f).obj U).left) :
      (show U from E U p).1 = ((openEtale hf ⋙ pointsOver f).obj U).hom p := by
    apply e.injective
    change e (e.symm ((baseOpen hf U).ι (evaluate ((baseOpen hf U).ι ≫ f) p))) = _
    rw [e.apply_symm_apply]
    rfl
  let H (U : Opens (space f)) : (openEtale hf ⋙ pointsOver f).obj U ≅ (opensOver (space f)).obj U :=
    Over.isoMk (TopCat.isoOfHomeo (E U)) (by ext p; exact he U p)
  refine NatIso.ofComponents H (fun {U V} a => ?_)
  apply CommaMorphism.ext
  · apply TopCat.ext
    intro p
    apply Subtype.ext
    change (show V from E V (((openEtale hf ⋙ pointsOver f).map a).left p)).1 =
      (show U from E U p).1
    rw [he, he]
    exact congrArg (fun k : ((openEtale hf ⋙ pointsOver f).obj U).left ⟶ space f => k p)
      (Over.w ((openEtale hf ⋙ pointsOver f).map a))
  · exact Subsingleton.elim _ _

instance openEtaleFull (hf : LocallyStone f) : (openEtale hf).Full where
  map_surjective {U V} a := by
    have h : baseOpen hf U ≤ baseOpen hf V := by
      intro x hx
      let w : (baseOpen hf U).toScheme := ⟨x, hx⟩
      have he := congrArg (fun k : (baseOpen hf U).toScheme ⟶ X => k w)
        (MorphismProperty.Over.w a)
      change (a.left w).1 = x at he
      exact he ▸ (a.left w).2
    let m : U ⟶ V := homOfLE (fun p hp => by
      have hx := h (show (pointHomeo hf) p ∈ baseOpen hf U from
        by change (pointHomeo hf).symm ((pointHomeo hf) p) ∈ U
           rw [Homeomorph.symm_apply_apply]
           exact hp)
      change (pointHomeo hf).symm ((pointHomeo hf) p) ∈ V at hx
      simpa only [Homeomorph.symm_apply_apply] using hx)
    refine ⟨m, ?_⟩
    apply MorphismProperty.Over.Hom.ext
    apply (cancel_mono (baseOpen hf V).ι).mp
    exact (MorphismProperty.Over.w ((openEtale hf).map m)).trans (MorphismProperty.Over.w a).symm

instance openEtaleFaithful (hf : LocallyStone f) : (openEtale hf).Faithful where
  map_injective _ := Subsingleton.elim _ _

theorem openEtaleCoverDense (hf : LocallyStone f) :
    (openEtale hf).IsCoverDense X.smallEtaleTopology where
  is_cover Y := by
    let S := Sieve.coverByImage (openEtale hf) Y
    obtain ⟨ι, Z, a, hS⟩ := S.exists_eq_ofArrows
    rw [show Sieve.coverByImage (openEtale hf) Y = S from rfl, hS,
      Scheme.ofArrows_mem_smallEtaleTopology_iff]
    apply Set.eq_univ_of_forall
    intro y
    let p : Y.left ⟶ X := Y.hom
    let : Etale p := inferInstanceAs (Etale Y.hom)
    obtain ⟨T, hT, hC, h₂, hD, c, hc, hcp, z, hz⟩ := etale_stone_chart hf p y
    let : IsOpenImmersion (c ≫ p) := hcp
    let U : Opens (space f) := ⟨(pointHomeo hf) ⁻¹' ((c ≫ p).opensRange : Set X),
      (c ≫ p).opensRange.isOpen.preimage (pointHomeo hf).continuous⟩
    have hr : Set.range (baseOpen hf U).ι ⊆ Set.range (c ≫ p) := by
      rintro _ ⟨w, rfl⟩
      have hw := w.2
      change (pointHomeo hf) ((pointHomeo hf).symm w.1) ∈
        (c ≫ p).opensRange at hw
      rw [Homeomorph.apply_symm_apply] at hw
      exact hw
    let l := IsOpenImmersion.lift (c ≫ p) (baseOpen hf U).ι hr
    have hl : l ≫ (c ≫ p) = (baseOpen hf U).ι := IsOpenImmersion.lift_fac ..
    let k : (openEtale hf).obj U ⟶ Y :=
      MorphismProperty.Over.homMk (l ≫ c) ((Category.assoc _ _ _).trans hl)
    have hk : S k := Presieve.in_coverByImage _ k
    rw [hS, Sieve.mem_ofArrows_iff] at hk
    obtain ⟨i, b, hb⟩ := hk
    have hz' : (c ≫ p) z ∈ baseOpen hf U := by
      change (pointHomeo hf) ((pointHomeo hf).symm ((c ≫ p) z)) ∈
        (c ≫ p).opensRange
      rw [Homeomorph.apply_symm_apply]
      exact ⟨z, rfl⟩
    let w : (baseOpen hf U).toScheme := ⟨(c ≫ p) z, hz'⟩
    have hw : l w = z := by
      apply (c ≫ p).injective
      exact congrArg (fun g : (baseOpen hf U).toScheme ⟶ X => g w) hl
    apply Set.mem_iUnion.mpr
    refine ⟨i, b.left w, ?_⟩
    have e := congrArg (fun g : (openEtale hf).obj U ⟶ Y => g.left w) hb
    change c (l w) = (a i).left (b.left w) at e
    exact e.symm.trans (hw ▸ hz)

theorem openEtaleDense (hf : LocallyStone f) :
    (openEtale hf).IsDenseSubsite (Opens.grothendieckTopology (space f)) X.smallEtaleTopology := by
  let := openEtaleCoverDense hf
  refine ⟨‹_›, inferInstance, inferInstance, ?_⟩
  intro U S
  obtain ⟨ι, V, a, rfl⟩ := S.exists_eq_ofArrows
  rw [Sieve.functorPushforward_ofArrows, Scheme.ofArrows_mem_smallEtaleTopology_iff,
    Opens.mem_grothendieckTopology]
  constructor
  · intro h p hp
    let x : (baseOpen hf U).toScheme := ⟨(pointHomeo hf) p, by
      change (pointHomeo hf).symm ((pointHomeo hf) p) ∈ U
      simpa only [Homeomorph.symm_apply_apply] using hp⟩
    obtain ⟨i, w, hw⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ i, Set.range ((openEtale hf).map (a i)).left by
      rw [h]; trivial)
    refine ⟨V i, a i, Sieve.ofArrows_mk _ _ i, ?_⟩
    have he := congrArg Subtype.val hw
    change (X.homOfLE (baseOpen_mono hf (leOfHom (a i))) w).1 = (pointHomeo hf) p at he
    have hw' := Scheme.homOfLE_apply (baseOpen_mono hf (leOfHom (a i)))
      (show (baseOpen hf (V i)).toScheme from w)
    have hv := w.2
    change (pointHomeo hf).symm w.1 ∈ V i at hv
    have eh : w.1 = (pointHomeo hf) p := hw'.symm.trans he
    simpa only [eh, Homeomorph.symm_apply_apply] using hv
  · intro h
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨W, b, hb, hx⟩ := h ((pointHomeo hf).symm x.1) x.2
    obtain ⟨i, d, hd⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hb
    apply Set.mem_iUnion.mpr
    refine ⟨i, ⟨x.1, leOfHom d hx⟩, ?_⟩
    apply Subtype.ext
    exact Scheme.homOfLE_apply (baseOpen_mono hf (leOfHom (a i))) _

def openEtaleTerminal (hf : LocallyStone f) :
    IsTerminal ((openEtale hf).obj ⊤) := by
  let U := baseOpen hf (⊤ : Opens (space f))
  let e : U.toScheme ≅ X := by
    letI : IsOpenImmersion U.ι :=
      inferInstanceAs (IsOpenImmersion (baseOpen hf (⊤ : Opens (space f))).ι)
    letI : IsIso U.ι := isIso_of_isOpenImmersion_of_opensRange_eq_top _ (by
      rw [Scheme.Opens.opensRange_ι]
      ext x
      rfl)
    exact asIso U.ι
  have he : e.hom = U.ι := rfl
  let k (W : X.Etale) : W ⟶ (openEtale hf).obj ⊤ :=
    MorphismProperty.Over.homMk (W.hom ≫ e.inv)
      (by
        change (W.hom ≫ e.inv) ≫ U.ι = W.hom
        exact (Category.assoc _ _ _).trans (by
          rw [← he, e.inv_hom_id]
          exact Category.comp_id W.hom))
  refine IsTerminal.ofUniqueHom k (fun W g => ?_)
  apply MorphismProperty.Over.Hom.ext
  apply (cancel_mono e.hom).mp
  exact he.symm ▸ (MorphismProperty.Over.w g).trans (MorphismProperty.Over.w (k W)).symm

theorem comparison_of_locallyStone (hf : LocallyStone f) (F : EtaleAb X) :
    AnalyticComparison f F := by
  let := pointsFull hf
  let := pointsFaithful hf
  let := openEtaleDense hf
  exact comparison_of_dense_opens (openEtale hf) (openIso hf) (openEtaleTerminal hf) F

end AnalyticSite

namespace StoneExample

def coefficient : EtaleAb doubledStone :=
  (constantSheaf _ _).obj (AddCommGrpCat.of (ULift.{1, 0} (ZMod 2)))

end StoneExample


namespace StoneExample

open TopologicalSpace

local instance : TopologicalSpace Rows := ⊥
local instance : DiscreteTopology Rows := ⟨rfl⟩

abbrev doubledSpace := AnalyticSite.space doubledStoneBase

def leftChart : Chart → doubledSpace :=
  (AnalyticSite.pointHomeo doubledStone_locallyStone).symm ∘
    pushout.inl overlap.ι overlap.ι ∘ LocallyConstantSpectrum.homeo

def rightChart : Chart → doubledSpace :=
  (AnalyticSite.pointHomeo doubledStone_locallyStone).symm ∘
    pushout.inr overlap.ι overlap.ι ∘ LocallyConstantSpectrum.homeo

theorem leftChart_open : IsOpenEmbedding leftChart := by
  have : IsOpenImmersion (pushout.inl overlap.ι overlap.ι) :=
    inferInstanceAs (IsOpenImmersion (colimit.ι (span overlap.ι overlap.ι) WalkingSpan.left))
  exact (AnalyticSite.pointHomeo doubledStone_locallyStone).symm.isOpenEmbedding.comp
    ((pushout.inl overlap.ι overlap.ι).isOpenEmbedding.comp
      (LocallyConstantSpectrum.homeo (T := Chart)).isOpenEmbedding)

theorem rightChart_open : IsOpenEmbedding rightChart := by
  have : IsOpenImmersion (pushout.inr overlap.ι overlap.ι) :=
    inferInstanceAs (IsOpenImmersion (colimit.ι (span overlap.ι overlap.ι) WalkingSpan.right))
  exact (AnalyticSite.pointHomeo doubledStone_locallyStone).symm.isOpenEmbedding.comp
    ((pushout.inr overlap.ι overlap.ι).isOpenEmbedding.comp
      (LocallyConstantSpectrum.homeo (T := Chart)).isOpenEmbedding)

def leftOpen : Opens doubledSpace := ⟨Set.range leftChart, leftChart_open.isOpen_range⟩
def rightOpen : Opens doubledSpace := ⟨Set.range rightChart, rightChart_open.isOpen_range⟩

theorem leftOpen_sup_rightOpen : leftOpen ⊔ rightOpen = ⊤ := by
  ext p
  refine ⟨fun _ => Opens.mem_top _, fun _ => ?_⟩
  let e := AnalyticSite.pointHomeo doubledStone_locallyStone
  let F := span overlap.ι overlap.ι
  obtain ⟨i, y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F (e p)
  cases i with
  | none =>
    change overlap.toScheme at y
    obtain ⟨t, ht⟩ := (LocallyConstantSpectrum.homeo (T := Chart)).surjective (overlap.ι y)
    left
    refine ⟨t, e.injective ?_⟩
    change e (e.symm (pushout.inl overlap.ι overlap.ι (LocallyConstantSpectrum.homeo t))) = e p
    rw [e.apply_symm_apply, ht]
    exact (congrArg (fun k : overlap.toScheme ⟶ doubledStone => k y)
      (colimit.w F WalkingSpan.Hom.fst)).trans hy
  | some j =>
    cases j
    · change chartScheme at y
      obtain ⟨t, rfl⟩ := (LocallyConstantSpectrum.homeo (T := Chart)).surjective y
      exact Or.inl ⟨t, (e.symm_apply_apply p).symm ▸ congrArg e.symm hy⟩
    · change chartScheme at y
      obtain ⟨t, rfl⟩ := (LocallyConstantSpectrum.homeo (T := Chart)).surjective y
      exact Or.inr ⟨t, (e.symm_apply_apply p).symm ▸ congrArg e.symm hy⟩

theorem leftChart_mem_rightOpen (t : Chart) :
    leftChart t ∈ rightOpen ↔ t ≠ (OnePoint.infty, OnePoint.infty) := by
  let e := AnalyticSite.pointHomeo doubledStone_locallyStone
  let F := span overlap.ι overlap.ι
  let h := LocallyConstantSpectrum.homeo (T := Chart)
  change (∃ s, e.symm (pushout.inr overlap.ι overlap.ι (h s)) =
    e.symm (pushout.inl overlap.ι overlap.ι (h t))) ↔ _
  constructor
  · rintro ⟨s, hs⟩
    have eq : colimit.ι F WalkingSpan.left (h t) = colimit.ι F WalkingSpan.right (h s) :=
      (e.symm.injective hs).symm
    obtain ⟨k, fl, fr, x, hl, _⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff F).1 eq
    cases k with
    | none =>
      have he : fl = WalkingSpan.Hom.fst := Subsingleton.elim _ _
      subst fl
      change overlap.toScheme at x
      change overlap.ι x = h t at hl
      intro ht
      apply x.2
      exact hl.trans (congrArg h ht)
    | some k =>
      cases k
      · change WidePushoutShape.Hom (.some WalkingPair.left) (.some WalkingPair.right) at fr
        cases fr
      · change WidePushoutShape.Hom (.some WalkingPair.right) (.some WalkingPair.left) at fl
        cases fl
  · intro ht
    have hm : h t ∈ overlap := fun hh => ht (h.injective hh)
    let x : overlap.toScheme := ⟨h t, hm⟩
    refine ⟨t, congrArg e.symm ?_⟩
    exact (congrArg (fun k : overlap.toScheme ⟶ doubledStone => k x)
      (pushout.condition (f := overlap.ι) (g := overlap.ι))).symm

def rowOpen : Opens doubledSpace :=
  ⟨leftChart '' {t : Chart | t.1 ≠ OnePoint.infty},
    leftChart_open.isOpenMap _ (isClosed_singleton.isOpen_compl.preimage continuous_fst)⟩

def columnOpen : Opens doubledSpace :=
  ⟨leftChart '' {t : Chart | t.2 ≠ OnePoint.infty},
    leftChart_open.isOpenMap _ (isClosed_singleton.isOpen_compl.preimage continuous_snd)⟩

theorem rowOpen_sup_columnOpen : rowOpen ⊔ columnOpen = leftOpen ⊓ rightOpen := by
  ext p
  constructor
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨⟨t, rfl⟩, (leftChart_mem_rightOpen t).2 (fun h => ht (congrArg Prod.fst h))⟩
    · exact ⟨⟨t, rfl⟩, (leftChart_mem_rightOpen t).2 (fun h => ht (congrArg Prod.snd h))⟩
  · rintro ⟨⟨t, rfl⟩, ht⟩
    have h := (leftChart_mem_rightOpen t).1 ht
    by_cases h₁ : t.1 = OnePoint.infty
    · exact Or.inr ⟨t, fun h₂ => h (Prod.ext h₁ h₂), rfl⟩
    · exact Or.inl ⟨t, h₁, rfl⟩

def rowPoint (a : Rows) (b : ColumnCompactification) : rowOpen :=
  ⟨leftChart (OnePoint.some a, b), ⟨_, by simp, rfl⟩⟩

def columnPoint (b : ℕ) (a : RowCompactification) : columnOpen :=
  ⟨leftChart (a, OnePoint.some b), ⟨_, by simp, rfl⟩⟩

theorem rowPoint_continuous (a : Rows) : Continuous (rowPoint a) :=
  (leftChart_open.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _

theorem columnPoint_continuous (b : ℕ) : Continuous (columnPoint b) :=
  (leftChart_open.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _

def cell (a : Rows) (b : ℕ) : (rowOpen ⊓ columnOpen : Opens doubledSpace) :=
  ⟨leftChart (OnePoint.some a, OnePoint.some b), (rowPoint a (OnePoint.some b)).2,
    (columnPoint b (OnePoint.some a)).2⟩

theorem cell_bijective : Function.Bijective (Function.uncurry cell) := by
  constructor
  · rintro ⟨a,b⟩ ⟨a',b'⟩ e
    have h := leftChart_open.injective
      (congrArg (fun x : (rowOpen ⊓ columnOpen : Opens doubledSpace) => x.1) e)
    exact Prod.ext (OnePoint.coe_injective (congrArg Prod.fst h))
      (OnePoint.coe_injective (congrArg Prod.snd h))
  · rintro ⟨p, ⟨t, h₁, rfl⟩, ⟨s, h₂, hs⟩⟩
    have e : s = t := leftChart_open.injective hs
    subst s
    rcases t with ⟨a,b⟩
    cases a with
    | none => exact (h₁ rfl).elim
    | some a =>
      cases b with
      | none => exact (h₂ rfl).elim
      | some b => exact ⟨(a,b), rfl⟩

theorem cell_isOpen (a : Rows) (b : ℕ) :
    IsOpen ({cell a b} : Set (rowOpen ⊓ columnOpen : Opens doubledSpace)) := by
  have h : IsOpen ({(OnePoint.some a, OnePoint.some b)} : Set Chart) := by
    rw [← Set.singleton_prod_singleton]
    exact (singleton_coe_clopen a).2.prod (singleton_coe_clopen b).2
  have he := (leftChart_open.isOpenMap _ h).preimage
    (continuous_subtype_val : Continuous (Subtype.val :
      (rowOpen ⊓ columnOpen : Opens doubledSpace) → doubledSpace))
  convert he using 1
  ext x
  simp [cell, Set.preimage, Subtype.ext_iff]

end StoneExample

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite TopologicalSpace Topology

namespace StoneCohomology

abbrev ab := AddCommGrpCat.{1}
abbrev site (T : TopCat.{1}) := Opens.grothendieckTopology T

def lcPresheaf (T : TopCat.{1}) (A : ab) : (Opens T)ᵒᵖ ⥤ ab where
  obj U := AddCommGrpCat.of (LocallyConstant U.unop A)
  map i := AddCommGrpCat.ofHom (LocallyConstant.comapAddMonoidHom
    ⟨(Opens.toTopCat T).map i.unop, ((Opens.toTopCat T).map i.unop).hom.continuous⟩)
  map_id U := by ext s x; rfl
  map_comp i j := by ext s x; rfl

def lcSheaf (T : TopCat.{1}) (A : ab) : Sheaf (site T) ab := by
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  refine ⟨lcPresheaf T A, (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget ab)).2 ?_⟩
  let E (U : (Opens T)ᵒᵖ) : LocallyConstant U.unop A ≃
      ((Opens.toTopCat T).obj U.unop ⟶ TopCat.of A) :=
    ⟨fun g => TopCat.ofHom ⟨g, g.isLocallyConstant.continuous⟩,
      fun g => ⟨g, (IsLocallyConstant.iff_continuous _).mpr g.hom.continuous⟩,
      fun _ => LocallyConstant.ext fun _ => rfl, fun _ => TopCat.ext fun _ => rfl⟩
  let e : lcPresheaf T A ⋙ forget ab ≅ (T.sheafToTop (TopCat.of A)).obj :=
    NatIso.ofComponents (fun U => Equiv.toIso (E U)) (fun i => by ext g; rfl)
  exact (Presheaf.isSheaf_of_iso_iff e).2 (T.sheafToTop (TopCat.of A)).property

def toLC (T : TopCat.{1}) (A : ab) :
    (Functor.const (Opens T)ᵒᵖ).obj A ⟶ lcPresheaf T A where
  app U := AddCommGrpCat.ofHom LocallyConstant.constAddMonoidHom
  naturality _ _ i := by ext a; rfl

def constantIsoLC (T : TopCat.{1}) (A : ab) :
    (constantSheaf (site T) ab).obj A ≅ lcSheaf T A := by
  have h : (site T).W (toLC T A) := by
    rw [GrothendieckTopology.W_iff_isLocallyBijective]
    constructor
    · constructor
      intro U a b hab x hx
      have e : a = b := congrArg (fun g : LocallyConstant U.unop A => g ⟨x, hx⟩) hab
      exact ⟨U.unop, 𝟙 _, by subst b; simp, hx⟩
    · constructor
      intro U s x hx
      change LocallyConstant U A at s
      let z : U := ⟨x, hx⟩
      let W : Opens T := ⟨Subtype.val '' {y : U | s y = s z},
        U.isOpenEmbedding.isOpenMap _ (s.isLocallyConstant (Set.singleton (s z)))⟩
      have hWU : W ≤ U := by rintro _ ⟨w, _, rfl⟩; exact w.2
      refine ⟨W, homOfLE hWU, ⟨s z, ?_⟩, ⟨z, rfl, rfl⟩⟩
      apply LocallyConstant.ext
      rintro ⟨w, ⟨y, hy, rfl⟩⟩
      exact hy.symm
  have hi : IsIso ((presheafToSheaf (site T) ab).map (toLC T A)) := by
    rwa [GrothendieckTopology.W_iff] at h
  exact @asIso _ _ _ _ ((presheafToSheaf (site T) ab).map (toLC T A)) hi ≪≫
    ((sheafificationNatIso (site T) ab).app (lcSheaf T A)).symm

abbrev freeOpen (T : TopCat.{1}) : Opens T ⥤ Sheaf (site T) ab :=
  yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙ presheafToSheaf (site T) ab

abbrev sections (T : TopCat.{1}) :=
  ((AddCommGrpCat.adj.whiskerRight (Opens T)ᵒᵖ).comp (sheafificationAdjunction (site T) ab))

def freeOpenEquiv {T : TopCat.{1}} (U : Opens T) (F : Sheaf (site T) ab) :
    ((freeOpen T).obj U ⟶ F) ≃ F.obj.obj (op U) :=
  ((sections T).homEquiv (yoneda.obj U) F).trans yonedaEquiv

theorem freeOpenEquiv_comp_left {T : TopCat.{1}} {U V : Opens T}
    (i : U ⟶ V) {F : Sheaf (site T) ab} (g : (freeOpen T).obj V ⟶ F) :
    freeOpenEquiv U F ((freeOpen T).map i ≫ g) =
      F.obj.map i.op (freeOpenEquiv V F g) := by
  unfold freeOpenEquiv
  exact (congrArg yonedaEquiv ((sections T).homEquiv_naturality_left (yoneda.map i) g)).trans
    (yonedaEquiv_naturality _ _).symm

theorem freeOpenEquiv_comp_right {T : TopCat.{1}} {U : Opens T}
    {F G : Sheaf (site T) ab} (g : (freeOpen T).obj U ⟶ F) (p : F ⟶ G) :
    freeOpenEquiv U G (g ≫ p) = p.hom.app (op U) (freeOpenEquiv U F g) := by
  unfold freeOpenEquiv
  exact (congrArg yonedaEquiv ((sections T).homEquiv_naturality_right g p)).trans
    (yonedaEquiv_comp _ _)

theorem freeOpenEquiv_sub {T : TopCat.{1}} (U : Opens T) (F : Sheaf (site T) ab)
    (a b : (freeOpen T).obj U ⟶ F) :
    freeOpenEquiv U F (a - b) = freeOpenEquiv U F a - freeOpenEquiv U F b := by
  let e := freeOpenEquiv U ((freeOpen T).obj U) (𝟙 _)
  have h (g : (freeOpen T).obj U ⟶ F) :
      freeOpenEquiv U F g = g.hom.app (op U) e := by
    simpa only [Category.id_comp] using
      (freeOpenEquiv_comp_right (𝟙 ((freeOpen T).obj U)) g)
  rw [h, h, h]
  rfl


end StoneCohomology

namespace ComplexPointTopology

open TopologicalSpace

/- A finite disjoint clopen refinement lets us glue local sections of
the cover over an entire chart. This makes the same two charts sufficient
for every surjective étale map to the doubled scheme. -/
theorem lift_from_stone {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    [TotallyDisconnectedSpace T] {X Y : Scheme.{0}} {f : X ⟶ ComplexSpec} (hf : LocallyStone f)
    (p : Y ⟶ X) [Etale p] (hp : Function.Surjective p)
    (q : Spec (StoneGerms.ring T) ⟶ X) :
    ∃ a : Spec (StoneGerms.ring T) ⟶ Y, a ≫ p = q := by
  classical
  let e := LocallyConstantSpectrum.homeo (T := T)
  let q' : T → X := q ∘ e
  have hlocal (t : T) : ∃ (V : Opens T) (s : V → Y),
      t ∈ V ∧ Continuous s ∧ ∀ v : V, p (s v) = q' v := by
    obtain ⟨y, hy⟩ := hp (q' t)
    obtain ⟨U, hU, hC, h₂, hD, c, hc, hcp, z, hz⟩ := etale_stone_chart hf p y
    let : IsOpenImmersion (c ≫ p) := hcp
    let E := (c ≫ p).isOpenEmbedding.toIsEmbedding.toHomeomorph
    let V : Opens T := ⟨q' ⁻¹' Set.range (c ≫ p),
      (c ≫ p).isOpenEmbedding.isOpen_range.preimage (q.continuous.comp e.continuous)⟩
    let g (v : V) : Set.range (c ≫ p) := ⟨q' v, v.2⟩
    refine ⟨V, c ∘ E.symm ∘ g, ⟨z, ?_⟩, ?_, ?_⟩
    · exact (congrArg p hz).trans hy
    · exact c.continuous.comp (E.symm.continuous.comp
        (((q.continuous.comp e.continuous).comp continuous_subtype_val).subtype_mk (fun v : V => v.2)))
    · intro v
      exact congrArg Subtype.val (E.apply_symm_apply (g v))
  choose V s hV hs hps using hlocal
  have hcov : IsOpenCover V := IsOpenCover.of_sets (fun i => (V i).isOpen)
    (Set.eq_univ_of_forall (fun i => Set.mem_iUnion_of_mem i (hV i)))
  obtain ⟨n, W, hW, hu, hd⟩ := hcov.exists_finite_nonempty_disjoint_clopen_cover
  choose k hk using fun i => (hW i).2
  have hidx (t : T) : ∃! i, t ∈ W i := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hu (Set.mem_univ t))
    exact ⟨i, hi, fun j hj => by
      by_contra hne
      exact Set.disjoint_left.mp (Clopens.coe_disjoint.mpr (hd hne)) hj hi⟩
  choose idx hidx' hunique using hidx
  let u (t : T) : Y := s (k (idx t)) ⟨t, hk _ (hidx' t)⟩
  have hcont : Continuous u := by
    apply continuous_of_continuousOn_iUnion_of_isOpen (s := fun i => (W i : Set T))
      _ (fun i => (W i).isOpen) (Set.eq_univ_of_univ_subset hu)
    intro i
    rw [continuousOn_iff_continuous_domRestrict]
    have hv : Continuous (fun t : (W i : Set T) => (⟨t.1, hk i t.2⟩ : V (k i))) :=
      continuous_subtype_val.subtype_mk _
    apply ((hs (k i)).comp hv).congr
    rintro ⟨t, ht⟩
    have h : idx t = i := (hunique t i ht).symm
    unfold u
    generalize hp' : hidx' t = ee
    cases h
    rfl
  obtain ⟨a, ha, _⟩ := lift_of_continuous hf p q (u ∘ e.symm)
    (hcont.comp e.symm.continuous) (by
      intro x
      exact (hps _ _).trans (congrArg q (e.apply_symm_apply x)))
  exact ⟨a, ha⟩

end ComplexPointTopology

namespace StoneExample

local instance : TopologicalSpace Rows := ⊥
local instance : DiscreteTopology Rows := ⟨rfl⟩

def chartInclusion (b : Bool) : chartScheme ⟶ doubledStone :=
  if b then pushout.inl _ _ else pushout.inr _ _

instance chartInclusion_open (b : Bool) : IsOpenImmersion (chartInclusion b) := by
  cases b
  · exact inferInstanceAs (IsOpenImmersion (colimit.ι (span overlap.ι overlap.ι) WalkingSpan.right))
  · exact inferInstanceAs (IsOpenImmersion (colimit.ι (span overlap.ι overlap.ι) WalkingSpan.left))

def chartCover : doubledStone.Etale := by
  letI : IsZariskiLocalAtSource (@Etale.{0}) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource (@Etale.{0}) RingHom.Etale inferInstance
  letI : Etale (Sigma.desc chartInclusion) :=
    IsZariskiLocalAtSource.sigmaDesc (P := @Etale.{0})
      (fun b => inferInstanceAs (Etale (chartInclusion b)))
  exact Scheme.Etale.mk (Sigma.desc chartInclusion)

theorem chartCover_refines (U : doubledStone.Etale) (hU : Function.Surjective U.hom) :
    Nonempty (chartCover ⟶ U) := by
  have h (b : Bool) : ∃ a : chartScheme ⟶ U.left, a ≫ U.hom = chartInclusion b :=
    ComplexPointTopology.lift_from_stone doubledStone_locallyStone U.hom hU (chartInclusion b)
  choose a ha using h
  refine ⟨MorphismProperty.Over.homMk (Sigma.desc a) ?_⟩
  change Sigma.desc a ≫ U.hom = Sigma.desc chartInclusion
  apply Sigma.hom_ext
  intro b
  exact (Category.assoc _ _ _).symm.trans (by
    rw [Sigma.ι_desc, ha, Sigma.ι_desc])

end StoneExample

namespace StoneExample

open TopologicalSpace StoneCohomology

local instance : TopologicalSpace Rows := ⊥
local instance : DiscreteTopology Rows := ⟨rfl⟩

abbrev two : ab := AddCommGrpCat.of (ULift.{1, 0} (ZMod 2))
abbrev lcTwo := lcSheaf doubledSpace two

def encode (b : Bool) : two := if b then 1 else 0
def decode (z : two) : Bool := decide (z.down = 1)

theorem decode_encode (b : Bool) : decode (encode b) = b := by
  cases b <;> decide

theorem decode_sub (x y : two) :
    decode (x - y) = Bool.xor (decode x) (decode y) := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  have h : ∀ a b : ZMod 2,
      decide (a - b = 1) = Bool.xor (decide (a = 1)) (decide (b = 1)) := by decide
  exact h x y

def transition : LocallyConstant (rowOpen ⊓ columnOpen : Opens doubledSpace) two := by
  let e := Equiv.ofBijective (Function.uncurry cell) cell_bijective
  let g (z : (rowOpen ⊓ columnOpen : Opens doubledSpace)) : two :=
    encode ((e.symm z).1.1 (e.symm z).2)
  letI : DiscreteTopology (rowOpen ⊓ columnOpen : Opens doubledSpace) :=
    discreteTopology_iff_isOpen_singleton.mpr (by
      intro z
      obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective z
      exact cell_isOpen a b)
  exact ⟨g, IsLocallyConstant.of_discrete g⟩

theorem transition_cell (a : Rows) (b : ℕ) : transition (cell a b) = encode (a.1 b) := by
  let e := Equiv.ofBijective (Function.uncurry cell) cell_bijective
  change encode ((e.symm (e (a,b))).1.1 (e.symm (e (a,b))).2) = encode (a.1 b)
  rw [Equiv.symm_apply_apply]

/- The punctured chart is covered by the row and column opens.
Their intersection is discrete. The transition section on that
intersection gives a nonzero boundary in degree one. -/
abbrev innerSquare := Opens.mayerVietorisSquare rowOpen columnOpen

abbrev transitionHom : innerSquare.shortComplex.X₁ ⟶ lcTwo :=
  (freeOpenEquiv (rowOpen ⊓ columnOpen) lcTwo).symm transition

theorem transition_not_lifted (m : innerSquare.shortComplex.X₂ ⟶ lcTwo) :
    innerSquare.shortComplex.f ≫ m ≠ transitionHom := by
  intro hm
  let i : (rowOpen ⊓ columnOpen : Opens doubledSpace) ⟶ rowOpen := homOfLE inf_le_left
  let j : (rowOpen ⊓ columnOpen : Opens doubledSpace) ⟶ columnOpen := homOfLE inf_le_right
  let l : (freeOpen doubledSpace).obj rowOpen ⟶ lcTwo := biprod.inl ≫ m
  let r : (freeOpen doubledSpace).obj columnOpen ⟶ lcTwo := biprod.inr ≫ m
  have hf : innerSquare.shortComplex.f =
      biprod.lift ((freeOpen doubledSpace).map i) (-((freeOpen doubledSpace).map j)) := rfl
  have hsum : innerSquare.shortComplex.f =
      (freeOpen doubledSpace).map i ≫ biprod.inl -
        (freeOpen doubledSpace).map j ≫ biprod.inr := by
    rw [hf, biprod.lift_eq, Preadditive.neg_comp]
    exact (sub_eq_add_neg ((freeOpen doubledSpace).map i ≫ biprod.inl)
      ((freeOpen doubledSpace).map j ≫ biprod.inr)).symm
  have hh :
      (freeOpen doubledSpace).map i ≫ l - (freeOpen doubledSpace).map j ≫ r =
        transitionHom := by
    have h' := hm
    rw [hsum] at h'
    have hs := Preadditive.sub_comp (C := Sheaf (site doubledSpace) ab)
      ((freeOpen doubledSpace).map i ≫ biprod.inl)
      ((freeOpen doubledSpace).map j ≫ biprod.inr) m
    exact (congrArg₂ (· - ·) (Category.assoc _ _ _).symm
      (Category.assoc _ _ _).symm).trans (hs.symm.trans h')
  let u : LocallyConstant rowOpen two := freeOpenEquiv rowOpen lcTwo l
  let v : LocallyConstant columnOpen two := freeOpenEquiv columnOpen lcTwo r
  have h := congrArg (freeOpenEquiv (rowOpen ⊓ columnOpen) lcTwo) hh
  rw [freeOpenEquiv_sub, freeOpenEquiv_comp_left, freeOpenEquiv_comp_left] at h
  have h₀ := (freeOpenEquiv (rowOpen ⊓ columnOpen) lcTwo).apply_symm_apply transition
  have h := h.trans h₀
  let row (a : Rows) : LocallyConstant ColumnCompactification Bool :=
    (u.comap ⟨rowPoint a, rowPoint_continuous a⟩).map decode
  let column (b : ℕ) : LocallyConstant RowCompactification Bool :=
    (v.comap ⟨columnPoint b, columnPoint_continuous b⟩).map decode
  obtain ⟨a,b,hab⟩ := transition_not_coboundary row column
  have ev := congrArg (fun s : LocallyConstant (rowOpen ⊓ columnOpen : Opens doubledSpace) two =>
    decode (s (cell a b))) h
  change decode (u (rowPoint a _) - v (columnPoint b _)) = decode (transition (cell a b)) at ev
  rw [transition_cell, decode_encode, decode_sub] at ev
  exact hab ev.symm

theorem inner_boundary_ne_zero [HasExt.{2} (AnalyticAb doubledStoneBase)] :
    (innerSquare.shortComplex_shortExact.extClass.comp
      (Abelian.Ext.mk₀ transitionHom) (by decide : 1 + 0 = 1)) ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := Abelian.Ext.contravariant_sequence_exact₁
    innerSquare.shortComplex_shortExact lcTwo (Abelian.Ext.mk₀ transitionHom) rfl h
  rw [← Abelian.Ext.mk₀_homEquiv₀_apply m, Abelian.Ext.mk₀_comp_mk₀] at hm
  exact transition_not_lifted _ (Abelian.Ext.homEquiv₀.symm.injective hm)

end StoneExample

namespace StoneCohomology

variable {T : TopCat.{1}}

theorem sections_surjective_of_profinite (U : Opens T)
    [CompactSpace U] [T2Space U] [TotallyDisconnectedSpace U]
    {F G : Sheaf (site T) ab} (p : F ⟶ G) (hEpi : Epi p) :
    Function.Surjective (p.hom.app (op U)) := by
  classical
  intro s
  have hp := (TopCat.Sheaf.isLocallySurjective_iff_epi p).2 hEpi
  have h := (TopCat.Presheaf.isLocallySurjective_iff p.hom).1 hp U s
  have h' (x : U) : ∃ (V : Opens T) (hv : V ≤ U) (t : F.obj.obj (op V)),
      p.hom.app (op V) t = G.obj.map (homOfLE hv).op s ∧ x.1 ∈ V := by
    obtain ⟨V, hv, ⟨t, ht⟩, hmem⟩ := h x.1 x.2
    exact ⟨V, hv, t, ht, hmem⟩
  choose V hVU t ht hmem using h'
  let R (x : U) : Opens U := ⟨Subtype.val ⁻¹' V x, (V x).isOpen.preimage continuous_subtype_val⟩
  have hR : IsOpenCover R := IsOpenCover.of_sets (fun x => (R x).isOpen)
    (Set.eq_univ_of_forall fun x => Set.mem_iUnion_of_mem x (hmem x))
  obtain ⟨n, W, hW, hcover, hdis⟩ := hR.exists_finite_nonempty_disjoint_clopen_cover
  choose k hk using fun i => (hW i).2
  let L (i : Fin n) : Opens T :=
    ⟨Subtype.val '' (W i : Set U), U.isOpenEmbedding.isOpenMap _ (W i).isOpen⟩
  have hL (i : Fin n) : L i ≤ V (k i) := by
    rintro _ ⟨x, hx, rfl⟩
    exact hk i hx
  let a (i : Fin n) : L i ⟶ U := homOfLE ((hL i).trans (hVU (k i)))
  let b (i : Fin n) : L i ⟶ V (k i) := homOfLE (hL i)
  have cov : Sieve.ofArrows L a ∈ site T U := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover (Set.mem_univ (⟨x,hx⟩ : U)))
    exact ⟨L i, a i, Sieve.ofArrows_mk _ _ i, ⟨⟨x,hx⟩, hi, rfl⟩⟩
  let PF := F.obj ⋙ forget ab
  let PG := G.obj ⋙ forget ab
  have sF : Presheaf.IsSheaf (site T) PF :=
    (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget ab)).1 F.property
  have sG : Presheaf.IsSheaf (site T) PG :=
    (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget ab)).1 G.property
  let q (i : Fin n) : PUnit ⟶ PF.obj (op (L i)) :=
    TypeCat.ofHom (fun _ => F.obj.map (b i).op (t (k i)))
  have compat {J : Opens T} {i j : Fin n} (d : J ⟶ L i) (e : J ⟶ L j)
      (_ : d ≫ a i = e ≫ a j) : q i ≫ PF.map d.op = q j ≫ PF.map e.op := by
    by_cases eq : i = j
    · subst j
      rw [Subsingleton.elim d e]
    · have hJ : J = ⊥ := by
        apply bot_unique
        intro x hx
        obtain ⟨y, hy, rfl⟩ := leOfHom d hx
        obtain ⟨z, hz, he⟩ := leOfHom e hx
        have hyz : z = y := Subtype.ext he
        subst z
        exact Set.disjoint_left.mp (Clopens.coe_disjoint.mpr (hdis eq)) hy hz
      exact (TopCat.Sheaf.isTerminalOfEqEmpty (⟨PF, sF⟩ : TopCat.Sheaf (Type 1) T) hJ).hom_ext _ _
  let l := sF.amalgamateOfArrows a cov q (fun _ _ _ d e h => compat d e h)
  refine ⟨l PUnit.unit, ?_⟩
  let p' := Functor.whiskerRight p.hom (forget ab)
  have he : l ≫ p'.app (op U) = TypeCat.ofHom (fun (_ : PUnit) => s) := by
    apply sG.hom_ext_ofArrows a cov
    intro i
    rw [Category.assoc, ← p'.naturality, ← Category.assoc, sF.amalgamateOfArrows_map]
    ext w
    have hnat := congrArg (fun f => f (t (k i))) (p.hom.naturality (b i).op)
    change p.hom.app (op (L i)) (F.obj.map (b i).op (t (k i))) =
      G.obj.map (a i).op s
    change p.hom.app (op (L i)) (F.obj.map (b i).op (t (k i))) =
      G.obj.map (b i).op (p.hom.app (op (V (k i))) (t (k i))) at hnat
    rw [hnat, ht, ← G.obj.map_comp_apply]
    congr 1
  exact congrArg (fun f => f PUnit.unit) he

theorem projective_freeOpen (U : Opens T)
    [CompactSpace U] [T2Space U] [TotallyDisconnectedSpace U] :
    Projective ((freeOpen T).obj U) where
  factors := by
    intro E X f p hp
    obtain ⟨s, hs⟩ := sections_surjective_of_profinite U p hp (freeOpenEquiv U _ f)
    refine ⟨(freeOpenEquiv U _).symm s, (freeOpenEquiv U _).injective ?_⟩
    rw [freeOpenEquiv_comp_right, Equiv.apply_symm_apply, hs]

end StoneCohomology

namespace StoneExample

open TopologicalSpace StoneCohomology

local instance : TopologicalSpace Rows := ⊥
local instance : DiscreteTopology Rows := ⟨rfl⟩

/- The two whole charts are profinite. Sections over either chart
lift through epimorphisms, so the outer boundary sends the nonzero class
on their intersection to a nonzero class in degree two. -/
abbrev outerSquare := Opens.mayerVietorisSquare leftOpen rightOpen

theorem outer_projective : Projective outerSquare.shortComplex.X₂ := by
  let er := rightChart_open.toIsEmbedding.toHomeomorph
  let el := leftChart_open.toIsEmbedding.toHomeomorph
  let : CompactSpace rightOpen := er.compactSpace
  let : CompactSpace leftOpen := el.compactSpace
  let : T2Space rightOpen := er.t2Space
  let : T2Space leftOpen := el.t2Space
  let : TotallyDisconnectedSpace rightOpen :=
    er.totallyDisconnectedSpace
  let : TotallyDisconnectedSpace leftOpen :=
    el.totallyDisconnectedSpace
  let := projective_freeOpen leftOpen
  let := projective_freeOpen rightOpen
  change Projective ((freeOpen doubledSpace).obj leftOpen ⊞ (freeOpen doubledSpace).obj rightOpen)
  infer_instance

theorem analytic_two_nonzero [HasExt.{2} (AnalyticAb doubledStoneBase)] :
    ∃ α : Abelian.Ext ((freeOpen doubledSpace).obj (⊤ : Opens doubledSpace)) lcTwo 2, α ≠ 0 := by
  have h₂ : innerSquare.shortComplex.X₃ = outerSquare.shortComplex.X₁ :=
    congrArg (freeOpen doubledSpace).obj rowOpen_sup_columnOpen
  have htop : outerSquare.shortComplex.X₃ =
      (freeOpen doubledSpace).obj (⊤ : Opens doubledSpace) :=
    congrArg (freeOpen doubledSpace).obj leftOpen_sup_rightOpen
  rw [← htop]
  let S := outerSquare.shortComplex
  let : Projective S.X₂ := outer_projective
  obtain ⟨a, ha⟩ : ∃ a : Abelian.Ext S.X₁ lcTwo 1, a ≠ 0 := by
    change ∃ a : Abelian.Ext outerSquare.shortComplex.X₁ lcTwo 1, a ≠ 0
    rw [← h₂]
    exact ⟨_, inner_boundary_ne_zero⟩
  refine ⟨outerSquare.shortComplex_shortExact.extClass.comp a rfl, fun hz => ?_⟩
  obtain ⟨b, hb⟩ := Abelian.Ext.contravariant_sequence_exact₁
    outerSquare.shortComplex_shortExact lcTwo a rfl hz
  have hb₀ : b = 0 := Abelian.Ext.eq_zero_of_projective b
  exact ha (by simpa [hb₀] using hb.symm)

end StoneExample

namespace TwoTerm

open CochainComplex HomComplex

variable {C : Type*} [Category C] [Abelian C]

abbrev s₀ (C : Type*) [Category C] [Preadditive C] [HasZeroObject C] :=
  CochainComplex.singleFunctor C 0

variable (S : ShortComplex C)

abbrev resolution := mappingCone ((s₀ C).map S.f)

def mapTo {L : CochainComplex C ℤ} (a : S.X₁ ⟶ L.X (-1))
    (b : S.X₂ ⟶ L.X 0) (hb : b ≫ L.d 0 1 = 0)
    (hd : a ≫ L.d (-1) 0 = S.f ≫ b) : resolution S ⟶ L := by
  let β : (s₀ C).obj S.X₂ ⟶ L :=
    HomologicalComplex.mkHomFromSingle b (by
      intro i hi
      have eq : 1 = i := by simpa using hi
      subst i
      exact hb)
  have hβ : Cochain.fromSingleMk b (by simp : (0 : ℤ) + 0 = 0) = Cochain.ofHom β := by
    apply (Cochain.fromSingleEquiv (by simp : (0 : ℤ) + 0 = 0)).injective
    rw [Cochain.fromSingleEquiv_fromSingleMk]
    symm
    change (HomologicalComplex.singleObjXSelf (.up ℤ) 0 S.X₂).inv ≫
      (Cochain.ofHom β).v 0 0 (add_zero 0) = b
    rw [Cochain.ofHom_v β 0]
    dsimp only [β]
    rw [HomologicalComplex.mkHomFromSingle_f, Iso.inv_hom_id_assoc]
  refine mappingCone.desc ((s₀ C).map S.f)
    (Cochain.fromSingleMk a (by simp : (0 : ℤ) + (-1) = -1)) β ?_
  rw [Cochain.δ_fromSingleMk _ _ _ 0 (by simp), hd, Cochain.fromSingleMk_precomp,
    hβ, Cochain.ofHom_comp]

theorem isZero_X (i : ℤ) (h₀ : i ≠ 0) (h₁ : i ≠ -1) :
    IsZero ((resolution S).X i) :=
  (mappingCone.isZero_X_iff _ i).2
    ⟨HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega),
      HomologicalComplex.isZero_single_obj_X _ _ _ _ h₀⟩

theorem mapTo_aug {L : CochainComplex C ℤ} (a : S.X₁ ⟶ L.X (-1))
    (b : S.X₂ ⟶ L.X 0) (hb : b ≫ L.d 0 1 = 0) (hd : a ≫ L.d (-1) 0 = S.f ≫ b)
    (ε : L ⟶ (s₀ C).obj S.X₃)
    (hε : b ≫ ε.f 0 = S.g ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 S.X₃).inv) :
    mapTo S a b hb hd ≫ ε = mappingCone.descShortComplex (S.map (s₀ C)) := by with_unfolding_all
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : i = 0
  · subst i
    apply mappingCone.ext_from _ 1 0 (by simp)
    · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega : (1 : ℤ) ≠ 0)).eq_of_src _ _
    · simp only [HomologicalComplex.comp_f]
      rw [← Category.assoc]
      unfold mapTo
      dsimp only
      erw [mappingCone.inr_f_desc_f ((s₀ C).map S.f)]
      have hg := mappingCone.inr_f_descShortComplex_f (S.map (s₀ C)) 0
      refine Eq.trans ?_ hg.symm
      erw [HomologicalComplex.mkHomFromSingle_f, Category.assoc, hε]
      exact (HomologicalComplex.single_map_f_self (.up ℤ) 0 S.g).symm
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).eq_of_tgt _ _

theorem quasiIso_mapTo_aug (hS : S.ShortExact) {L : CochainComplex C ℤ}
    (a : S.X₁ ⟶ L.X (-1)) (b : S.X₂ ⟶ L.X 0) (hb : b ≫ L.d 0 1 = 0)
    (hd : a ≫ L.d (-1) 0 = S.f ≫ b)
    (ε : L ⟶ (s₀ C).obj S.X₃)
    (hε : b ≫ ε.f 0 = S.g ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 S.X₃).inv) :
    QuasiIso (mapTo S a b hb hd ≫ ε) := by
  rw [mapTo_aug S a b hb hd ε hε]
  exact mappingCone.quasiIso_descShortComplex
    (hS.map_of_exact (HomologicalComplex.single C (.up ℤ) 0))

end TwoTerm

namespace DoubledOrigin

open AlgebraicTopology
open scoped Simplicial

abbrev cechTerminal (X : Scheme.{0}) := Scheme.Etale.mk (𝟙 X)

variable {X : Scheme.{0}}

abbrev cechNat (V : X.Etale) :=
  (alternatingFaceMapComplex (EtaleAb X)).obj (cechAugmented V).left

abbrev cechNatAug (V : X.Etale) :=
  AlternatingFaceMapComplex.ε.app (cechAugmented V)

abbrev cechMap (V : X.Etale) : V ⟶ cechTerminal X :=
  MorphismProperty.Over.homMk V.hom (Category.comp_id V.hom)

def cechVertex {W V : X.Etale} (k : W ⟶ V) :
    W ⟶ (cechArrow V).cechNerve.obj (op ⦋0⦌) :=
  WidePullback.lift (arrows := fun _ : Fin 1 => cechMap V) (k ≫ cechMap V)
    (fun _ => k) (fun _ => rfl)

def cechEdge {W V : X.Etale} (l r : W ⟶ V) :
    W ⟶ (cechArrow V).cechNerve.obj (op ⦋1⦌) :=
  WidePullback.lift (arrows := fun _ : Fin 2 => cechMap V) (l ≫ cechMap V)
    (fun i => if i = 0 then r else l)
    (fun _ => (FiniteConstantEtale.terminalIsTerminal X).hom_ext _ _)

theorem cechEdge_face {W V : X.Etale} (l r : W ⟶ V) (i : Fin 2) :
    cechEdge l r ≫ (cechArrow V).cechNerve.δ i =
      cechVertex (if i = 0 then l else r) := by with_unfolding_all
  apply WidePullback.hom_ext
  · intro j
    change Fin 1 at j
    have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    change (cechEdge l r ≫ WidePullback.lift (arrows := fun _ : Fin 1 => cechMap V)
        (WidePullback.base (fun _ : Fin 2 => cechMap V))
        (fun j => WidePullback.π (fun _ : Fin 2 => cechMap V)
          ((SimplexCategory.δ i).toOrderHom j)) _) ≫
        WidePullback.π (fun _ : Fin 1 => cechMap V) 0 =
      cechVertex _ ≫ WidePullback.π (fun _ : Fin 1 => cechMap V) 0
    erw [Category.assoc, WidePullback.lift_π]
    unfold cechEdge cechVertex
    erw [WidePullback.lift_π, WidePullback.lift_π]
    fin_cases i <;> rfl
  · exact (FiniteConstantEtale.terminalIsTerminal X).hom_ext _ _

theorem cechVertex_natural {D W V : X.Etale} (i : D ⟶ W) (k : W ⟶ V) :
    i ≫ cechVertex k = cechVertex (i ≫ k) := by with_unfolding_all
  apply WidePullback.hom_ext
  · intro j
    change Fin 1 at j
    change (i ≫ cechVertex k) ≫ WidePullback.π (fun _ : Fin 1 => cechMap V) j =
      cechVertex (i ≫ k) ≫ WidePullback.π (fun _ : Fin 1 => cechMap V) j
    erw [Category.assoc, cechVertex, WidePullback.lift_π, cechVertex, WidePullback.lift_π]
  · exact (FiniteConstantEtale.terminalIsTerminal X).hom_ext _ _

theorem cechVertex_aug {W V : X.Etale} (k : W ⟶ V) :
    (freeEtaleSheaf X).map (cechVertex k) ≫ (cechNatAug V).f 0 =
      (freeEtaleSheaf X).map (k ≫ cechMap V) := by with_unfolding_all
  erw [AlternatingFaceMapComplex.ε_app_f_zero]
  change (freeEtaleSheaf X).map (cechVertex k) ≫
    (freeEtaleSheaf X).map (WidePullback.base (fun _ : Fin 1 => cechMap V)) = _
  erw [← Functor.map_comp, cechVertex, WidePullback.lift_base]

theorem cechEdge_d {W V : X.Etale} (l r : W ⟶ V) :
    (freeEtaleSheaf X).map (cechEdge l r) ≫ (cechNat V).d 1 0 =
      (freeEtaleSheaf X).map (cechVertex l) - (freeEtaleSheaf X).map (cechVertex r) := by
  rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
    ← sub_eq_add_neg]
  change (freeEtaleSheaf X).map (cechEdge l r) ≫
      (freeEtaleSheaf X).map ((cechArrow V).cechNerve.δ 0) -
    (freeEtaleSheaf X).map (cechEdge l r) ≫
      (freeEtaleSheaf X).map ((cechArrow V).cechNerve.δ 1) = _
  rw [← Functor.map_comp, ← Functor.map_comp, cechEdge_face, cechEdge_face]
  rfl

def chartPairSquare {A B V : X.Etale} (l : A ⟶ V) (r : B ⟶ V) :
    Square X.Etale where
  X₁ := pullback (l ≫ cechMap V) (r ≫ cechMap V)
  X₂ := A
  X₃ := B
  X₄ := cechTerminal X
  f₁₂ := pullback.fst _ _
  f₁₃ := pullback.snd _ _
  f₂₄ := l ≫ cechMap V
  f₃₄ := r ≫ cechMap V
  fac := pullback.condition

theorem chartPair_isPullback {A B V : X.Etale} (l : A ⟶ V) (r : B ⟶ V) :
    (chartPairSquare l r).IsPullback :=
  Square.IsPullback.mk _ (pullbackIsPullback _ _)

abbrev freeEtaleSections (X : Scheme.{0}) :=
  (AddCommGrpCat.adj.whiskerRight X.Etaleᵒᵖ).comp
    (sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{1})

def freeEtaleEquiv (W : X.Etale) (F : EtaleAb X) :
    ((freeEtaleSheaf X).obj W ⟶ F) ≃ F.obj.obj (op W) :=
  ((freeEtaleSections X).homEquiv (yoneda.obj W ⋙ uliftFunctor.{1, 0}) F).trans
    uliftYonedaEquiv

theorem freeEtaleEquiv_naturality {A B : X.Etale} (i : A ⟶ B) {F : EtaleAb X}
    (g : (freeEtaleSheaf X).obj B ⟶ F) :
    freeEtaleEquiv A F ((freeEtaleSheaf X).map i ≫ g) =
      F.obj.map i.op (freeEtaleEquiv B F g) := by with_unfolding_all
  unfold freeEtaleEquiv
  exact (congrArg uliftYonedaEquiv
    ((freeEtaleSections X).homEquiv_naturality_left (Functor.whiskerRight (yoneda.map i) _) g)).trans
    (uliftYonedaEquiv_naturality _ _).symm

theorem freeEtale_pushout (S : Square X.Etale) [Mono S.f₂₄] [Mono S.f₃₄]
    (hpb : S.IsPullback) (hcov : Sieve.ofTwoArrows S.f₂₄ S.f₃₄ ∈ X.smallEtaleTopology S.X₄) :
    (S.map (freeEtaleSheaf X)).IsPushout := by with_unfolding_all
  rw [Square.isPushout_iff_op_map_yoneda_isPullback]
  intro F
  let P := F.obj ⋙ forget AddCommGrpCat.{1}
  have hF : Presheaf.IsSheaf X.smallEtaleTopology P :=
    (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat.{1})).1 F.property
  apply (Square.IsPullback.iff_of_equiv _ (S.op.map P)
    (freeEtaleEquiv S.X₄ F) (freeEtaleEquiv S.X₂ F)
    (freeEtaleEquiv S.X₃ F) (freeEtaleEquiv S.X₁ F) ?_ ?_ ?_ ?_).2
  · apply Square.IsPullback.mk
    refine PullbackCone.IsLimit.mk _ (fun s => hF.amalgamateOfArrows _ hcov
      (fun j => WalkingPair.casesOn j s.fst s.snd) (fun W => ?_)) ?_ ?_ ?_
    · rintro (_ | _) (_ | _) a b fac
      · obtain rfl : a = b := (cancel_mono S.f₂₄).mp fac
        rfl
      · obtain ⟨φ, rfl, rfl⟩ := PullbackCone.IsLimit.lift' hpb.isLimit _ _ fac
        erw [op_comp, op_comp, P.map_comp, P.map_comp, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ P.map φ.op) s.condition
      · obtain ⟨φ, rfl, rfl⟩ := PullbackCone.IsLimit.lift' hpb.isLimit _ _ fac.symm
        erw [op_comp, op_comp, P.map_comp, P.map_comp, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ P.map φ.op) s.condition.symm
      · obtain rfl : a = b := (cancel_mono S.f₃₄).mp fac
        rfl
    · exact fun s => hF.amalgamateOfArrows_map _ _ _ _ WalkingPair.left
    · exact fun s => hF.amalgamateOfArrows_map _ _ _ _ WalkingPair.right
    · intro s m hm₁ hm₂
      apply hF.hom_ext_ofArrows _ hcov
      rintro (_ | _)
      · rw [hF.amalgamateOfArrows_map _ _ _ _ WalkingPair.left]
        exact hm₁
      · rw [hF.amalgamateOfArrows_map _ _ _ _ WalkingPair.right]
        exact hm₂
  all_goals
    funext g
    exact freeEtaleEquiv_naturality _ g

abbrev freeEtaleShort (S : Square X.Etale) :
    ShortComplex (EtaleAb X) :=
  let sq := S.map (freeEtaleSheaf X)
  ShortComplex.mk (biprod.lift sq.f₁₂ (-sq.f₁₃)) (biprod.desc sq.f₂₄ sq.f₃₄)
    sq.cokernelCofork.condition

theorem freeEtaleShort_exact (S : Square X.Etale) [Mono S.f₂₄] [Mono S.f₃₄]
    (hpb : S.IsPullback) (hcov : Sieve.ofTwoArrows S.f₂₄ S.f₃₄ ∈ X.smallEtaleTopology S.X₄) :
    (freeEtaleShort S).ShortExact := by
  let C := freeEtaleShort S
  have h : C.Exact ∧ Epi C.g := C.exact_and_epi_g_iff_g_is_cokernel.2
    ⟨(freeEtale_pushout S hpb hcov).isColimitCokernelCofork⟩
  have : Mono S.f₁₃ := hpb.mono_f₁₃
  have hm : Mono (C.f ≫ biprod.snd) := by
    change Mono (biprod.lift ((freeEtaleSheaf X).map S.f₁₂)
      (-((freeEtaleSheaf X).map S.f₁₃)) ≫ biprod.snd)
    rw [biprod.lift_snd]
    have : Mono ((freeEtaleSheaf X).map S.f₁₃) := by
      unfold freeEtaleSheaf
      infer_instance
    infer_instance
  exact { exact := h.1, mono_f := mono_of_mono _ biprod.snd, epi_g := h.2 }

end DoubledOrigin

namespace DoubledOrigin

open AlgebraicTopology

/- The overlap maps to the Čech edge ordered so that its boundary is
the left vertex minus the right vertex. The resulting map out of the
two-term complex recovers the short exact sequence after augmentation. -/
set_option maxHeartbeats 1600000 in
theorem coveringPair_resolution {X : Scheme.{0}} {A B V : X.Etale} (l : A ⟶ V) (r : B ⟶ V)
    [Mono (l ≫ cechMap V)] [Mono (r ≫ cechMap V)]
    (h : Sieve.ofTwoArrows (l ≫ cechMap V) (r ≫ cechMap V) ∈
      X.smallEtaleTopology (cechTerminal X)) :
    ∃ (K : CochainComplex (EtaleAb X) ℤ) (j : K ⟶ cechChains V),
      IsZero (K.X (-2)) ∧ QuasiIso (j ≫ cechAugmentation V) := by with_unfolding_all
  let S := chartPairSquare l r
  let : Mono S.f₂₄ := ‹Mono (l ≫ cechMap V)›
  let : Mono S.f₃₄ := ‹Mono (r ≫ cechMap V)›
  let C := freeEtaleShort S
  let G := freeEtaleSheaf X
  let emb := ComplexShape.embeddingDownNat
  let e₀ := (cechNat V).extendXIso emb (i := 0) (i' := 0) rfl
  let e₁ := (cechNat V).extendXIso emb (i := 1) (i' := -1) rfl
  let u : S.X₁ ⟶ V := S.f₁₂ ≫ l
  let v : S.X₁ ⟶ V := S.f₁₃ ≫ r
  let m : C.X₁ ⟶ (cechNat V).X 1 := G.map (cechEdge u v)
  let a : C.X₁ ⟶ (cechChains V).X (-1) := m ≫ e₁.inv
  let b₀ : C.X₂ ⟶ (cechNat V).X 0 :=
    biprod.desc (G.map (cechVertex l)) (G.map (cechVertex r))
  let b : C.X₂ ⟶ (cechChains V).X 0 := b₀ ≫ e₀.inv
  have hb : b ≫ (cechChains V).d 0 1 = 0 := by
    change b ≫ ((cechNat V).extend emb).d 0 1 = 0
    erw [HomologicalComplex.extend_d_from_eq_zero (cechNat V) emb 0 1 0 rfl (by decide)]
    exact comp_zero (f := b)
  have hd : a ≫ (cechChains V).d (-1) 0 = C.f ≫ b := by
    change (m ≫ e₁.inv) ≫ ((cechNat V).extend emb).d (-1) 0 =
      C.f ≫ b₀ ≫ e₀.inv
    erw [HomologicalComplex.extend_d_eq (cechNat V) emb (i := 1) (j := 0) (i' := -1) (j' := 0) rfl rfl]
    change (m ≫ e₁.inv) ≫ e₁.hom ≫ (cechNat V).d 1 0 ≫ e₀.inv = _
    have hm : m ≫ (cechNat V).d 1 0 =
        G.map (cechVertex u) - G.map (cechVertex v) := cechEdge_d u v
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, hm, ← Category.assoc]
    congr 1
    change G.map (cechVertex u) - G.map (cechVertex v) =
      biprod.lift (G.map S.f₁₂) (-(G.map S.f₁₃)) ≫
        biprod.desc (G.map (cechVertex l)) (G.map (cechVertex r))
    erw [biprod.lift_desc, Preadditive.neg_comp, ← sub_eq_add_neg,
      ← G.map_comp, ← G.map_comp]
    erw [cechVertex_natural, cechVertex_natural]
  let P := (HomologicalComplex.single (EtaleAb X) (.down ℕ) 0).obj C.X₃
  let aug : cechNat V ⟶ P := cechNatAug V
  let e := HomologicalComplex.extendSingleIso emb C.X₃ 0 0 rfl
  let ε : cechChains V ⟶ (TwoTerm.s₀ (EtaleAb X)).obj C.X₃ :=
    cechAugmentation V ≫ e.hom
  have hε : b ≫ ε.f 0 =
      C.g ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 C.X₃).inv := by
    change (b₀ ≫ e₀.inv) ≫
      (HomologicalComplex.extendMap aug emb ≫ e.hom).f 0 = _
    erw [HomologicalComplex.comp_f,
      HomologicalComplex.extendMap_f aug emb (i := 0) (i' := 0) rfl]
    dsimp only [e, P]
    erw [HomologicalComplex.extendSingleIso_hom_f]
    let p₀ : (cechNat V).X 0 ⟶ C.X₃ := (cechNatAug V).f 0
    let eP : (P.extend emb).X 0 ≅ C.X₃ := P.extendXIso emb (i := 0) (i' := 0) rfl
    change (b₀ ≫ e₀.inv) ≫ (e₀.hom ≫ p₀ ≫ eP.inv) ≫ eP.hom ≫
      (HomologicalComplex.singleObjXSelf (.down ℕ) 0 C.X₃).hom ≫
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 C.X₃).inv = _
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have hsingle : (HomologicalComplex.singleObjXSelf (.down ℕ) 0 C.X₃).hom = 𝟙 C.X₃ := rfl
    have hbd : b₀ ≫ p₀ = C.g := by
      change biprod.desc (G.map (cechVertex l)) (G.map (cechVertex r)) ≫ p₀ =
        biprod.desc (G.map (l ≫ cechMap V)) (G.map (r ≫ cechMap V))
      apply biprod.hom_ext'
      · erw [← Category.assoc, biprod.inl_desc, biprod.inl_desc]
        exact cechVertex_aug l
      · erw [← Category.assoc, biprod.inr_desc, biprod.inr_desc]
        exact cechVertex_aug r
    erw [hsingle, Category.id_comp]
    let sZ := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 C.X₃).inv
    exact (Category.assoc b₀ p₀ sZ).symm.trans (congrArg (· ≫ sZ) hbd)
  let j := TwoTerm.mapTo C a b hb hd
  refine ⟨TwoTerm.resolution C, j, TwoTerm.isZero_X C (-2) (by decide) (by decide), ?_⟩
  have hj : QuasiIso (j ≫ ε) :=
    TwoTerm.quasiIso_mapTo_aug C (freeEtaleShort_exact S (chartPair_isPullback l r) h) a b hb hd ε hε
  let η : cechBase X ⟶ (TwoTerm.s₀ (EtaleAb X)).obj C.X₃ := e.hom
  let : IsIso η := by
    change IsIso e.hom
    infer_instance
  let : QuasiIso η := inferInstance
  apply (quasiIso_iff_comp_right (j ≫ cechAugmentation V) η).1
  erw [Category.assoc]
  exact hj

end DoubledOrigin

namespace StoneExample

open TopologicalSpace

open DoubledOrigin

local instance : TopologicalSpace Rows := ⊥
local instance : DiscreteTopology Rows := ⟨rfl⟩

abbrev chartEtale (b : Bool) : doubledStone.Etale := Scheme.Etale.mk (chartInclusion b)

def intoChartCover (b : Bool) : chartEtale b ⟶ chartCover :=
  MorphismProperty.Over.homMk (Sigma.ι (fun _ : Bool => chartScheme) b)
    (Sigma.ι_desc chartInclusion b)

instance chartMono (b : Bool) : Mono (intoChartCover b ≫ cechMap chartCover) := by
  apply (Scheme.Etale.forget doubledStone ⋙ Over.forget doubledStone).mono_of_mono_map
  change Mono (Sigma.ι (fun _ : Bool => chartScheme) b ≫ chartCover.hom)
  rw [show chartCover.hom = Sigma.desc chartInclusion from rfl, Sigma.ι_desc]
  infer_instance

theorem chartPair_covers :
    Sieve.ofTwoArrows (intoChartCover true ≫ cechMap chartCover)
      (intoChartCover false ≫ cechMap chartCover) ∈
    doubledStone.smallEtaleTopology (cechTerminal doubledStone) := by
  rw [Sieve.ofTwoArrows, Scheme.ofArrows_mem_smallEtaleTopology_iff]
  apply Set.eq_univ_of_forall
  intro x
  let e := AnalyticSite.pointHomeo doubledStone_locallyStone
  have hx : e.symm x ∈ leftOpen ⊔ rightOpen := leftOpen_sup_rightOpen.symm ▸ Opens.mem_top _
  rcases hx with ⟨t, ht⟩ | ⟨t, ht⟩
  · apply Set.mem_iUnion_of_mem WalkingPair.left
    refine ⟨LocallyConstantSpectrum.homeo t, ?_⟩
    change (Sigma.ι (fun _ : Bool => chartScheme) true ≫ Sigma.desc chartInclusion)
      (LocallyConstantSpectrum.homeo t) = x
    rw [Sigma.ι_desc]
    exact (e.apply_symm_apply _).symm.trans ((congrArg e ht).trans (e.apply_symm_apply x))
  · apply Set.mem_iUnion_of_mem WalkingPair.right
    refine ⟨LocallyConstantSpectrum.homeo t, ?_⟩
    change (Sigma.ι (fun _ : Bool => chartScheme) false ≫ Sigma.desc chartInclusion)
      (LocallyConstantSpectrum.homeo t) = x
    rw [Sigma.ι_desc]
    exact (e.apply_symm_apply _).symm.trans ((congrArg e ht).trans (e.apply_symm_apply x))

theorem chartCover_resolution :
    ∃ (K : CochainComplex (EtaleAb doubledStone) ℤ) (j : K ⟶ cechChains chartCover),
      IsZero (K.X (-2)) ∧ QuasiIso (j ≫ cechAugmentation chartCover) :=
  coveringPair_resolution (intoChartCover true) (intoChartCover false) chartPair_covers

end StoneExample

namespace StoneCohomology

open TopologicalSpace

def freeOneIso : AddCommGrpCat.free.obj (PUnit : Type 1) ≅
    AddCommGrpCat.of (ULift.{1, 0} ℤ) :=
  ((FreeAbelianGroup.uniqueEquiv (PUnit : Type 1)).trans
    (show ℤ ≃+ ULift.{1, 0} ℤ from ⟨Equiv.ulift.symm, fun _ _ => rfl⟩)).toAddCommGrpIso

def freeOpenTopIso (T : TopCat.{1}) :
    (freeOpen T).obj (⊤ : Opens T) ≅ constantIntegers (site T) := by
  let e : yoneda.obj (⊤ : Opens T) ≅ (Functor.const _).obj (PUnit : Type 1) :=
    NatIso.ofComponents (fun U => by
      letI : Unique (U.unop ⟶ (⊤ : Opens T)) :=
        ⟨⟨isTerminalTop.from _⟩, fun _ => Subsingleton.elim _ _⟩
      exact (Equiv.equivPUnit _).toIso) (fun _ => by ext x; exact PUnit.ext _ _)
  exact (presheafToSheaf _ _).mapIso
    (isoWhiskerRight e AddCommGrpCat.free ≪≫
      Functor.constComp _ _ _ ≪≫ (Functor.const _).mapIso freeOneIso)

def freeEtaleTerminalIso (X : Scheme.{0}) :
    (freeEtaleSheaf X).obj (Scheme.Etale.mk (𝟙 X)) ≅ constantIntegers X.smallEtaleTopology := by
  let e : yoneda.obj (Scheme.Etale.mk (𝟙 X)) ⋙ uliftFunctor.{1, 0} ≅
      (Functor.const _).obj (PUnit : Type 1) :=
    NatIso.ofComponents (fun U => by
      let T := FiniteConstantEtale.terminalIsTerminal X
      letI : Unique (ULift.{1, 0} (U.unop ⟶ Scheme.Etale.mk (𝟙 X))) :=
        ⟨⟨⟨T.from _⟩⟩, fun z => ULift.ext _ _ (T.hom_ext z.down _)⟩
      exact (Equiv.equivPUnit (ULift.{1, 0} (U.unop ⟶ Scheme.Etale.mk (𝟙 X)))).toIso)
      (fun _ => by ext x; exact PUnit.ext _ _)
  exact (presheafToSheaf _ _).mapIso
    (isoWhiskerRight e AddCommGrpCat.free ≪≫
      Functor.constComp _ _ _ ≪≫ (Functor.const _).mapIso freeOneIso)

end StoneCohomology

namespace StoneExample

local instance : TopologicalSpace Rows := ⊥
local instance : DiscreteTopology Rows := ⟨rfl⟩

open StoneCohomology

def coefficientAnalyticIso :
    (analyticPullback doubledStoneBase).obj coefficient ≅ lcTwo := by
  let hf := doubledStone_locallyStone
  let i := AnalyticSite.openEtale hf
  letI := AnalyticSite.pointsFull hf
  letI := AnalyticSite.pointsFaithful hf
  letI := AnalyticSite.openEtaleDense hf
  exact ((AnalyticSite.restrictionIso i (AnalyticSite.openIso hf)).app coefficient).symm ≪≫
    ((equivCommuteConstant' (site doubledSpace) AddCommGrpCat.{1} doubledStone.smallEtaleTopology
      i isTerminalTop (AnalyticSite.openEtaleTerminal hf)).app two).symm ≪≫
    constantIsoLC doubledSpace two

theorem etale_two_nonzero :
    letI : HasExt.{2} (EtaleAb doubledStone) := HasExt.standard _
    ∃ α : Abelian.Ext ((freeEtaleSheaf doubledStone).obj
        (Scheme.Etale.mk (𝟙 doubledStone))) coefficient 2, α ≠ 0 := by
  let : HasExt.{2} (EtaleAb doubledStone) := HasExt.standard _
  let : HasExt.{2} (AnalyticAb doubledStoneBase) := HasExt.standard _
  obtain ⟨a, ha⟩ := analytic_two_nonzero
  let e := freeOpenTopIso doubledSpace
  let b := (Abelian.Ext.mk₀ e.inv).comp (a.comp (Abelian.Ext.mk₀ coefficientAnalyticIso.inv)
    (Nat.add_zero 2)) (Nat.zero_add 2)
  have hb : b ≠ 0 := by
    intro hz
    have hh := congrArg (fun x => (Abelian.Ext.mk₀ e.hom).comp
      (x.comp (Abelian.Ext.mk₀ coefficientAnalyticIso.hom) (Nat.add_zero 2))
      (Nat.zero_add 2)) hz
    apply ha
    simpa only [b, Abelian.Ext.comp_assoc_of_third_deg_zero, ← Abelian.Ext.comp_assoc_of_second_deg_zero,
      Abelian.Ext.mk₀_comp_mk₀_assoc, e.hom_inv_id, Abelian.Ext.mk₀_id_comp,
      Abelian.Ext.mk₀_comp_mk₀, coefficientAnalyticIso.inv_hom_id,
      Abelian.Ext.comp_mk₀_id, Abelian.Ext.zero_comp, Abelian.Ext.comp_zero] using hh
  obtain ⟨ha', hl, hc, iso, h⟩ :=
    AnalyticSite.comparison_of_locallyStone doubledStone_locallyStone coefficient
  let := ha'
  let := hl
  let := hc
  obtain ⟨c, hcb⟩ := (h 2).surjective b
  have hc₀ : c ≠ 0 := by
    intro hz
    apply hb
    rw [← hcb, hz]
    simp
  let E := freeEtaleTerminalIso doubledStone
  refine ⟨(Abelian.Ext.mk₀ E.hom).comp c (Nat.zero_add 2), fun hz => hc₀ ?_⟩
  have hh := congrArg (fun x => (Abelian.Ext.mk₀ E.inv).comp x (Nat.zero_add 2)) hz
  simpa only [Abelian.Ext.mk₀_comp_mk₀_assoc, E.inv_hom_id, Abelian.Ext.mk₀_id_comp,
    Abelian.Ext.comp_zero] using hh

theorem derived_two_nonzero :
    ∃ α : DerivedCategory.Q.obj (DoubledOrigin.cechBase doubledStone) ⟶
      DerivedCategory.Q.obj (singleAt coefficient (-2)), α ≠ 0 := by with_unfolding_all
  let C := EtaleAb doubledStone
  let Q := DerivedCategory.Q (C := C)
  let Z := (freeEtaleSheaf doubledStone).obj (Scheme.Etale.mk (𝟙 doubledStone))
  let : HasExt.{2} C := HasExt.standard _
  obtain ⟨a, ha⟩ := etale_two_nonzero
  let e : DoubledOrigin.cechBase doubledStone ≅ (CochainComplex.singleFunctor C 0).obj Z :=
    HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat Z 0 0 rfl
  let e' := ((DerivedCategory.singleFunctors C).shiftIso 2 (-2) 0 (by decide)).app coefficient
  refine ⟨(Q.mapIso e).hom ≫ a.hom ≫ e'.hom, fun hz => ha ?_⟩
  apply Abelian.Ext.homEquiv.injective
  change a.hom = Abelian.Ext.hom (0 : Abelian.Ext Z coefficient 2)
  erw [Abelian.Ext.zero_hom]
  have h : a.hom ≫ e'.hom = 0 := (cancel_epi (Q.mapIso e).hom).mp
    (hz.trans (comp_zero (f := (Q.mapIso e).hom)).symm)
  exact (cancel_mono e'.hom).mp (h.trans (zero_comp (f := e'.hom)).symm)

end StoneExample

namespace DoubledOrigin

/- A representative on any cover pulls back to a map from K to a
complex concentrated in degree −2. This map vanishes, and the augmented
map out of K becomes invertible in the derived category. -/
theorem cech_two_of_short_refining_model {X : Scheme.{0}} {F : EtaleAb X}
    (V : X.Etale)
    (href : ∀ U : X.Etale, Function.Surjective U.hom → Nonempty (V ⟶ U))
    {K : CochainComplex (EtaleAb X) ℤ} (hK : IsZero (K.X (-2)))
    (j : K ⟶ cechChains V) (hj : QuasiIso (j ≫ cechAugmentation V))
    (α : DerivedCategory.Q.obj (cechBase X) ⟶ DerivedCategory.Q.obj (singleAt F (-2)))
    (hα : α ≠ 0) : ¬ CechComparison F 2 := by
  intro h
  let Q := DerivedCategory.Q (C := EtaleAb X)
  obtain ⟨U, hU, c, hc⟩ := h.1 α
  obtain ⟨r⟩ := href U hU
  let k := j ≫ cechRefinement r
  have hk : k ≫ c = 0 := by
    apply HomologicalComplex.hom_ext
    intro i
    by_cases hi : i = -2
    · subst i
      exact hK.eq_of_src _ _
    · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).eq_of_tgt _ _
  have he : (j ≫ cechRefinement r) ≫ cechAugmentation U =
      j ≫ cechAugmentation V := by
    rw [Category.assoc, cechAugmentation_natural r]
  have hzero : Q.map (j ≫ cechAugmentation V) ≫ α = 0 := by
    calc
      Q.map (j ≫ cechAugmentation V) ≫ α =
          Q.map k ≫ (Q.map (cechAugmentation U) ≫ α) := by
        have he' : j ≫ cechAugmentation V = k ≫ cechAugmentation U := he.symm
        rw [he', Functor.map_comp, Category.assoc]
      _ = Q.map (k ≫ c) := (congrArg (Q.map k ≫ ·) hc).trans (Q.map_comp k c).symm
      _ = 0 := by rw [hk, Functor.map_zero]
  let : IsIso (Q.map (j ≫ cechAugmentation V)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (EtaleAb X) _).2 hj
  exact hα ((cancel_epi (Q.map (j ≫ cechAugmentation V))).mp (by simpa using hzero))

end DoubledOrigin

theorem OMA.solution : type_of% @OMA.S_mo_316580.main := by
  refine ⟨StoneExample.doubledStone, StoneExample.doubledStoneBase,
    StoneExample.coefficient, FiniteConstantEtale.constructible _ _ inferInstance,
    AnalyticSite.comparison_of_locallyStone StoneExample.doubledStone_locallyStone _, ?_⟩
  intro h
  obtain ⟨K, j, hK, hj⟩ := StoneExample.chartCover_resolution
  obtain ⟨α, hα⟩ := StoneExample.derived_two_nonzero
  exact DoubledOrigin.cech_two_of_short_refining_model StoneExample.chartCover
    StoneExample.chartCover_refines hK j hj α hα (h 2)

end
