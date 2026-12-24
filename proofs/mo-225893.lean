import OMAStatements.S_mo_225893

open OMA.S_mo_225893

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents
open CategoryTheory.Category
noncomputable section
namespace Thinning

variable {C D : Type*} [Category* C] [Category* D]
variable (j : C ⥤ D) [j.Full] [j.Faithful]

abbrev K := (functorExtension₂ C D).obj j

lemma extendFF : (K j).Full ∧ (K j).Faithful := by
  have h : (K j).FullyFaithful :=
    { preimage := fun {X Y} f =>
        { f := j.preimage (X := X.X) (Y := Y.X) f.f
          comm := by
            apply j.map_injective
            erw [Functor.map_comp, Functor.map_comp, j.map_preimage (X := X.X) (Y := Y.X) f.f]
            exact f.comm }
      preimage_map := by
        intro X Y f
        apply Karoubi.hom_ext
        exact j.preimage_map f.f
      map_preimage := by
        intro X Y f
        apply Karoubi.hom_ext
        exact j.map_preimage (X := X.X) (Y := Y.X) f.f }
  exact ⟨h.full, h.faithful⟩

/-- Every formal summand of a retract of jX is a summand of jX itself. -/
lemma extendES (h : ∀ Y : D, ∃ (X : C) (i : Y ⟶ j.obj X) (r : j.obj X ⟶ Y), i ≫ r = 𝟙 Y) :
    (K j).EssSurj := by
  constructor
  intro Y
  obtain ⟨X, i, r, hir⟩ := h Y.X
  let p := j.preimage (r ≫ Y.p ≫ i)
  have hp : j.map p = r ≫ Y.p ≫ i := j.map_preimage _
  have idem : p ≫ p = p := by
    apply j.map_injective
    rw [Functor.map_comp, hp]
    simp only [assoc, reassoc_of% hir, Karoubi.idem_assoc]
  let P : Karoubi C := ⟨X, p, idem⟩
  refine ⟨P, ⟨⟨⟨r ≫ Y.p, ?_⟩, ⟨Y.p ≫ i, ?_⟩, ?_, ?_⟩⟩⟩
  · change j.map p ≫ (r ≫ Y.p) ≫ Y.p = r ≫ Y.p
    simp only [hp, assoc, reassoc_of% hir, Karoubi.idem]
  · change Y.p ≫ (Y.p ≫ i) ≫ j.map p = Y.p ≫ i
    simp only [hp, assoc, reassoc_of% hir, Karoubi.idem_assoc]
  · apply Karoubi.hom_ext
    change (r ≫ Y.p) ≫ (Y.p ≫ i) = j.map p
    simp only [hp, assoc, Karoubi.idem_assoc]
  · apply Karoubi.hom_ext
    change (Y.p ≫ i) ≫ (r ≫ Y.p) = Y.p
    simp only [assoc, reassoc_of% hir, Karoubi.idem]

/-- A fully faithful inclusion containing a retract presentation of every
object induces an equivalence on diagrams for idempotent complete targets. -/
lemma restriction (h : ∀ Y : D, ∃ (X : C) (i : Y ⟶ j.obj X) (r : j.obj X ⟶ Y), i ≫ r = 𝟙 Y)
    (A : Type*) [Category* A] [IsIdempotentComplete A] :
    ((Functor.whiskeringLeft C D A).obj j).IsEquivalence := by
  have : (K j).IsEquivalence := ⟨(extendFF j).2, (extendFF j).1, extendES j h⟩
  let F := (Functor.whiskeringLeft D (Karoubi D) A).obj (toKaroubi D)
  let G := (Functor.whiskeringLeft C D A).obj j
  let F' := (Functor.whiskeringLeft (Karoubi C) (Karoubi D) A).obj (K j)
  let G' := (Functor.whiskeringLeft C (Karoubi C) A).obj (toKaroubi C)
  have α : toKaroubi C ⋙ K j ≅ j ⋙ toKaroubi D :=
    (functorExtension₂CompWhiskeringLeftToKaroubiIso C D).app j
  have β : F' ⋙ G' ≅ F ⋙ G :=
    (Functor.whiskeringLeft C (Karoubi D) A).mapIso α
  have : (F ⋙ G).IsEquivalence := Functor.isEquivalence_of_iso β
  exact Functor.isEquivalence_of_comp_left F G
end Thinning
end

namespace Thinning
open Opposite

lemma presentation (X : SimplexCategoryᵒᵖ) :
    ∃ (m : OddIndexᵒᵖ) (i : X ⟶ oddIn.op.obj m) (r : oddIn.op.obj m ⟶ X), i ≫ r = 𝟙 X := by
  induction X using Opposite.rec with
  | op X =>
    obtain ⟨n⟩ := X
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · replace hm : n = 2*m := by omega
      subst n
      let z : Fin (2*m+1) := 0
      refine ⟨op m, (SimplexCategory.σ z).op, (SimplexCategory.δ z.castSucc).op, ?_⟩
      exact congrArg Quiver.Hom.op (SimplexCategory.δ_comp_σ_self (i := z))
    · subst n
      exact ⟨op m, 𝟙 _, 𝟙 _, Category.id_comp _⟩

lemma restrictOdd (A : Type*) [Category* A] [IsIdempotentComplete A] :
    (oddRes A).IsEquivalence := by
  let : oddIn.Full := inferInstanceAs (inducedFunctor _).Full
  let : oddIn.Faithful := inferInstanceAs (inducedFunctor _).Faithful
  exact restriction oddIn.op presentation A

lemma noFull (F : SimplexCategory ⥤ OddIndex) : ¬ F.Full := by
  intro h
  let z := SimplexCategory.mk 0
  let n : ℕ := F.obj z
  let i : Fin (2*n+1+1) := 0
  let j : Fin (2*n+1+1) := ⟨1, by omega⟩
  let a : F.obj z ⟶ F.obj z := InducedCategory.homMk (SimplexCategory.const _ _ i)
  let b : F.obj z ⟶ F.obj z := InducedCategory.homMk (SimplexCategory.const _ _ j)
  have hab : F.preimage a = F.preimage b := by
    apply SimplexCategory.Hom.ext
    ext k
    exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  have heq : a = b := by simpa only [F.map_preimage] using congrArg F.map hab
  have hij : i = j := congrArg (fun f : F.obj z ⟶ F.obj z =>
    (SimplexCategory.Hom.toOrderHom (oddIn.map f)) i) heq
  have hv : (0 : ℕ) = 1 := congrArg Fin.val hij
  exact Nat.zero_ne_one hv

end Thinning

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open CategoryTheory.MorphismProperty

noncomputable section

namespace Replacement

/- We first construct the nonnegative projective model by duality.
The same recognition lemma will then produce the model on presheaves. -/

section Recognition
variable {B : Type*} [Category* B] [HasFiniteLimits B] [HasFiniteColimits B]

/-- Recognition with cofibrations defined by lifting against trivial fibrations. -/
lemma recognize (W P : MorphismProperty B)
    [W.HasTwoOutOfThreeProperty] [W.IsStableUnderRetracts] [P.IsStableUnderRetracts]
    (a : HasFactorization (P.llp ⊓ W) P)
    (b : HasFactorization (P ⊓ W).llp (P ⊓ W)) : HasModel W := by
  let : CategoryWithWeakEquivalences B := ⟨W⟩
  let : CategoryWithFibrations B := ⟨P⟩
  let : CategoryWithCofibrations B := ⟨(P ⊓ W).llp⟩
  have le : P.llp ≤ (P ⊓ W).llp := antitone_llp inf_le_left
  have le' : (P ⊓ W).llp ⊓ W ≤ P.llp := by
    intro X Y f hf
    let d := factorizationData (P.llp ⊓ W) P f
    have hp : W d.p := W.of_precomp d.i d.p d.hi.2 (d.fac.symm ▸ hf.2)
    have : HasLiftingProperty f d.p := hf.1 d.p ⟨d.hp, hp⟩
    exact of_retract (RetractArrow.ofLeftLiftingProperty d.fac) d.hi.1
  have fac : HasFactorization ((P ⊓ W).llp ⊓ W) P := by
    refine ⟨fun f => ?_⟩
    let d := factorizationData (P.llp ⊓ W) P f
    exact ⟨{ d with hi := ⟨le d.i d.hi.1, d.hi.2⟩ }⟩
  let M : ModelCategory B :=
    { categoryWithWeakEquivalences := inferInstance
      categoryWithFibrations := inferInstance
      categoryWithCofibrations := inferInstance
      cm2 := (inferInstance : W.HasTwoOutOfThreeProperty)
      cm3a := (inferInstance : W.IsStableUnderRetracts)
      cm3b := (inferInstance : P.IsStableUnderRetracts)
      cm3c := (inferInstance : (P ⊓ W).llp.IsStableUnderRetracts)
      cm4a i p _ _ _ := le' i (mem_trivialCofibrations i) p (mem_fibrations p)
      cm4b i p _ _ _ := (show (P ⊓ W).llp i from mem_cofibrations i) p (mem_trivialFibrations p)
      cm5a := fac
      cm5b := b }
  exact ⟨M, rfl⟩
end Recognition

lemma transport {B D : Type*} [Category* B] [Category* D] (e : B ≌ D)
    (M : ModelCategory D) : ∃ N : ModelCategory B, Transports e.functor N M := by
  let : CategoryWithFibrations B := ⟨(fibrations D).inverseImage e.functor⟩
  let : CategoryWithCofibrations B := ⟨(cofibrations D).inverseImage e.functor⟩
  let : CategoryWithWeakEquivalences B := ⟨(weakEquivalences D).inverseImage e.functor⟩
  exact ⟨ModelCategory.transport e rfl rfl rfl, rfl, rfl, rfl⟩

lemma pullModel {B D : Type*} [Category* B] [Category* D] (e : B ≌ D)
    {W : MorphismProperty D} (h : HasModel W) : HasModel (W.inverseImage e.functor) := by
  obtain ⟨M, rfl⟩ := h
  obtain ⟨N, hN⟩ := transport e M
  exact ⟨N, hN.2.2⟩

section Nonnegative
open ComplexShape HomologicalComplex CochainComplex CategoryTheory.Abelian

variable {A : Type*} [Category* A] [Abelian A]

/-- Exactness at the extra degree and injectivity there split the quotient
used by good truncation at degree zero. -/
lemma splitZero (Z : CochainComplex A ℤ) [Z.IsStrictlyGE (-1)] [Injective (Z.X (-1))]
    (hz : Z.ExactAt (-1)) : IsSplitEpi (Z.pOpcycles 0) := by
  let S : ShortComplex A := ShortComplex.mk (Z.d (-1) 0) (Z.pOpcycles 0) (by simp)
  have : Mono S.f := by
    let T := Z.sc' (-2) (-1) 0
    have hT : T.Exact := by
      rwa [← Z.exactAt_iff' (-2) (-1) 0 (by norm_num) (by norm_num)]
    exact hT.mono_g ((Z.isZero_of_isStrictlyGE (-1) (-2)).eq_of_src ..)
  have hs : S.ShortExact :=
    { exact := S.exact_of_g_is_cokernel (Z.opcyclesIsCokernel (-1) 0 (by norm_num)) }
  exact IsSplitEpi.mk' ⟨_, hs.splittingOfInjective.s_g⟩

lemma splitTrunc (Z : CochainComplex A ℤ) [Z.IsStrictlyGE (-1)] [Injective (Z.X (-1))]
    (hz : Z.ExactAt (-1)) (i : ℤ) :
    IsSplitEpi ((HomologicalComplex.πTruncGE Z embeddingUpNat).f i) := by
  by_cases! hn : ∃ n, embeddingUpNat.f n = i
  · obtain ⟨n, hn⟩ := hn
    unfold HomologicalComplex.πTruncGE
    rw [embeddingUpNat.liftExtend_f _ _ hn]
    unfold HomologicalComplex.truncGE
    suffices IsSplitEpi ((Z.restrictionToTruncGE' embeddingUpNat).f n) by infer_instance
    cases n with
    | zero =>
      have hb : embeddingUpNat.BoundaryGE 0 :=
        embeddingUpNat.boundaryGE (i' := -1) (by norm_num) (by simp)
      rw [Z.restrictionToTruncGE'_f_eq_iso_hom_pOpcycles_iso_inv embeddingUpNat
        (i' := 0) (by simp) hb]
      have := splitZero Z hz
      infer_instance
    | succ n =>
      have := Z.isIso_restrictionToTruncGE' embeddingUpNat (n + 1)
        (embeddingUpNat.not_boundaryGE_next (j := n) (by simp))
      infer_instance
  · exact IsSplitEpi.mk' ⟨0, (isZero_extend_X _ _ i hn).eq_of_src _ _⟩

lemma descendFibration {X Y Z : A} {p : X ⟶ Y} {q : Z ⟶ Y} (r : X ⟶ Z)
    [IsSplitEpi r] (h : r ≫ q = p) (hp : epiWithInjectiveKernel p) :
    epiWithInjectiveKernel q := by
  subst p
  apply of_retract _ hp
  exact
    { i := Arrow.homMk (section_ r) (𝟙 Y) (by simp)
      r := Arrow.homMk r (𝟙 Y) (by simp) }

open scoped CochainComplex.Plus.modelCategoryQuillen

lemma plusLift {X Y U V : CochainComplex A ℤ} [X.IsStrictlyGE 0] [Y.IsStrictlyGE (-1)]
    [U.IsStrictlyGE 0] [V.IsStrictlyGE 0] (i : X ⟶ Y) (p : U ⟶ V) [Mono i]
    (hp : degreewiseEpiWithInjectiveKernel p) (h : QuasiIso i ∨ QuasiIso p) :
    HasLiftingProperty i p := by
  let X' : Plus A := ⟨X, 0, inferInstance⟩
  let Y' : Plus A := ⟨Y, -1, inferInstance⟩
  let U' : Plus A := ⟨U, 0, inferInstance⟩
  let V' : Plus A := ⟨V, 0, inferInstance⟩
  let j : X' ⟶ Y' := ObjectProperty.homMk i
  let q : U' ⟶ V' := ObjectProperty.homMk p
  have : Mono j := (Plus.mono_iff j).mpr (by exact ‹Mono i›)
  have : Fibration q := ⟨hp⟩
  have : HasLiftingProperty j q := by
    rcases h with hi | hq
    · have : WeakEquivalence j := ⟨hi⟩
      infer_instance
    · have : WeakEquivalence q := ⟨hq⟩
      infer_instance
  refine ⟨fun {f g} sq => ?_⟩
  let a : X' ⟶ U' := ObjectProperty.homMk f
  let b : Y' ⟶ V' := ObjectProperty.homMk g
  have t : CommSq a j q b := ⟨(Plus.ι A).map_injective sq.w⟩
  exact CommSq.HasLift.mk'
    { l := t.lift.hom
      fac_left := congrArg (Plus.ι A).map t.fac_left
      fac_right := congrArg (Plus.ι A).map t.fac_right }

/-- Extend a nonnegative cochain complex by zero in negative degrees. -/
abbrev E (A : Type*) [Category* A] [Abelian A] := embeddingUpNat.extendFunctor A

lemma existsDesc {Z : CochainComplex A ℤ} {Y : CochainComplex A ℕ}
    (p : Z ⟶ (E A).obj Y) :
    ∃ q : (E A).obj (Z.truncGE' embeddingUpNat) ⟶ (E A).obj Y,
      HomologicalComplex.πTruncGE Z embeddingUpNat ≫ q = p := by
  change Z ⟶ Y.extend embeddingUpNat at p
  change ∃ q : HomologicalComplex.truncGE Z embeddingUpNat ⟶ Y.extend embeddingUpNat,
    HomologicalComplex.πTruncGE Z embeddingUpNat ≫ q = p
  let r := HomologicalComplex.πTruncGE (Y.extend embeddingUpNat) embeddingUpNat
  have : IsIso r := by unfold r; infer_instance
  refine ⟨HomologicalComplex.truncGEMap p embeddingUpNat ≫ inv r, ?_⟩
  rw [← Category.assoc, HomologicalComplex.πTruncGE_naturality]
  rw [Category.assoc, IsIso.hom_inv_id r, Category.comp_id]

/-- A lift into an extended complex descends through good truncation.
The quotient is epic, so the second triangle remains commutative. -/
lemma liftTrunc {X U V : CochainComplex A ℕ} {Z : CochainComplex A ℤ}
    {i : (E A).obj X ⟶ Z}
    {j : X ⟶ Z.truncGE' embeddingUpNat}
    (hj : (E A).map j = i ≫ HomologicalComplex.πTruncGE Z embeddingUpNat)
    (p : U ⟶ V) (h : HasLiftingProperty i ((E A).map p)) :
    HasLiftingProperty j p := by
  let r : Z ⟶ (E A).obj (Z.truncGE' embeddingUpNat) :=
    HomologicalComplex.πTruncGE Z embeddingUpNat
  have : Epi r := inferInstanceAs (Epi (HomologicalComplex.πTruncGE Z embeddingUpNat))
  change (E A).map j = i ≫ r at hj
  refine ⟨fun {a b} sq => ?_⟩
  have t : CommSq ((E A).map a) i ((E A).map p) (r ≫ (E A).map b) := by
    constructor
    rw [← Functor.map_comp, sq.w, Functor.map_comp, hj, Category.assoc]
  obtain ⟨l, hl⟩ := existsDesc t.lift
  change r ≫ l = t.lift at hl
  refine CommSq.HasLift.mk' { l := (E A).preimage l, fac_left := ?_, fac_right := ?_ }
  · apply (E A).map_injective
    rw [Functor.map_comp, Functor.map_preimage, hj, Category.assoc, hl, t.fac_left]
  · apply (E A).map_injective
    rw [Functor.map_comp, Functor.map_preimage, ← cancel_epi r, ← Category.assoc, hl, t.fac_right]

abbrev injFib (A : Type*) [Category* A] [Abelian A] :
    MorphismProperty (CochainComplex A ℕ) :=
  degreewiseEpiWithInjectiveKernel.inverseImage (E A)

lemma quasiE {X Y : CochainComplex A ℕ} (f : X ⟶ Y) :
    QuasiIso ((E A).map f) ↔ QuasiIso f :=
  quasiIso_extendMap_iff f embeddingUpNat

lemma strictE (X : CochainComplex A ℕ) : CochainComplex.IsStrictlyGE ((E A).obj X) 0 :=
  inferInstanceAs (CochainComplex.IsStrictlyGE (X.extend embeddingUpNat) 0)

lemma supportE (X : CochainComplex A ℕ) : ((E A).obj X).IsSupported embeddingUpNat :=
  inferInstanceAs ((X.extend embeddingUpNat).IsSupported embeddingUpNat)

/-- Truncate a bounded-below factorization. At least one factor is a
quasi-isomorphism, so the middle complex has zero negative homology. -/
lemma adjust {X Y : CochainComplex A ℕ} (f : X ⟶ Y)
    {Z : CochainComplex A ℤ} [Z.IsStrictlyGE (-1)]
    (i : (E A).obj X ⟶ Z) (p : Z ⟶ (E A).obj Y)
    [Mono i] (hp : degreewiseEpiWithInjectiveKernel p)
    (fac : i ≫ p = (E A).map f) (h : QuasiIso i ∨ QuasiIso p) :
    ∃ (T : CochainComplex A ℕ) (j : X ⟶ T) (q : T ⟶ Y), j ≫ q = f ∧ injFib A q ∧
      (QuasiIso i → QuasiIso j) ∧ (QuasiIso p → QuasiIso q) ∧
      ∀ ⦃U V : CochainComplex A ℕ⦄ (s : U ⟶ V), injFib A s →
        (QuasiIso i ∨ QuasiIso s) → HasLiftingProperty j s := by
  have hs : Z.IsSupported embeddingUpNat := by
    rcases h with hi | hq
    · exact (isSupported_iff_of_quasiIso i embeddingUpNat).mp (supportE X)
    · exact (isSupported_iff_of_quasiIso p embeddingUpNat).mpr (supportE Y)
  have hz : Z.ExactAt (-1) := hs.exactAt (-1) (by simp)
  have := strictE Y
  have : Injective (Z.X (-1)) :=
    (epiWithInjectiveKernel_iff_of_isZero (p.f (-1))
      (isZero_of_isStrictlyGE ((E A).obj Y) 0 (-1))).mp (hp _)
  let r : Z ⟶ (E A).obj (Z.truncGE' embeddingUpNat) :=
    HomologicalComplex.πTruncGE Z embeddingUpNat
  have hr : QuasiIso r := (quasiIso_πTruncGE_iff_isSupported Z embeddingUpNat).mpr hs
  obtain ⟨t, ht⟩ := existsDesc p
  change r ≫ t = p at ht
  let j := (E A).preimage (i ≫ r)
  let q := (E A).preimage t
  have hj : (E A).map j = i ≫ r := (E A).map_preimage _
  have hq : (E A).map q = t := (E A).map_preimage _
  refine ⟨_, j, q, ?_, ?_, ?_, ?_, ?_⟩
  · apply (E A).map_injective
    rw [Functor.map_comp, hj, hq, Category.assoc, ht, fac]
  · change degreewiseEpiWithInjectiveKernel ((E A).map q)
    rw [hq]
    intro n
    have : IsSplitEpi (r.f n) := splitTrunc Z hz n
    exact descendFibration (r.f n) (congrArg (fun g => g.f n) ht) (hp n)
  · intro hi
    rw [← quasiE, hj]
    infer_instance
  · intro hp'
    rw [← quasiE, hq]
    have : QuasiIso (r ≫ t) := ht.symm ▸ hp'
    exact quasiIso_of_comp_left r t
  · intro U V s hfs hw
    apply liftTrunc hj
    have := strictE X
    have := strictE U
    have := strictE V
    exact plusLift i _ hfs (hw.imp_right (quasiE s).mpr)

lemma nonnegModel (A : Type*) [Category* A] [Abelian A] [EnoughInjectives A] :
    HasModel (HomologicalComplex.quasiIso A (up ℕ)) := by
  apply recognize _ (injFib A)
  · refine ⟨fun {X Y} f => ?_⟩
    have := strictE X
    have := strictE Y
    have : CochainComplex.IsStrictlyGE ((E A).obj X) (-1 + 1) := by
      rw [neg_add_cancel]; exact strictE X
    have : CochainComplex.IsStrictlyGE ((E A).obj Y) (-1) :=
      isStrictlyGE_of_ge _ (-1) 0 (by decide)
    obtain ⟨Z, _, i, p, _, hi, hp, h⟩ := Plus.modelCategoryQuillen.cm5a ((E A).map f) (-1)
    obtain ⟨T, j, q, hjq, hq, hw, _, hl⟩ := adjust f i p hp h (.inl hi)
    exact ⟨⟨T, j, q, hjq, ⟨fun _ _ s hs => hl s hs (.inl hi), hw hi⟩, hq⟩⟩
  · refine ⟨fun {X Y} f => ?_⟩
    have := strictE X
    have := strictE Y
    have : CochainComplex.IsStrictlyGE ((E A).obj X) (-1 + 1) := by
      rw [neg_add_cancel]; exact strictE X
    have : CochainComplex.IsStrictlyGE ((E A).obj Y) (-1) :=
      isStrictlyGE_of_ge _ (-1) 0 (by decide)
    obtain ⟨Z, _, i, p, _, hp, hw, h⟩ := cm5b ((E A).map f) (-1)
    obtain ⟨T, j, q, hjq, hq, _, hwq, hl⟩ := adjust f i p hp h (.inr hw)
    exact ⟨⟨T, j, q, hjq, fun _ _ s hs => hl s hs.1 (.inr hs.2), hq, hwq hw⟩⟩

end Nonnegative

lemma opModel {B : Type*} [Category* B] {W : MorphismProperty B} (h : HasModel W) :
    HasModel W.op := by
  obtain ⟨M, rfl⟩ := h
  exact ⟨inferInstance, rfl⟩

lemma chainModel (A : Type*) [Category* A] [Abelian A] [EnoughProjectives A] :
    HasModel (chainW A) := by
  let e : ChainComplex A ℕ ≌ (CochainComplex Aᵒᵖ ℕ)ᵒᵖ :=
    (HomologicalComplex.opEquivalence A (ComplexShape.down ℕ)).rightOp
  have he : (HomologicalComplex.quasiIso Aᵒᵖ (ComplexShape.up ℕ)).op.inverseImage e.functor =
      chainW A := by
    ext X Y f
    exact HomologicalComplex.quasiIso_opFunctor_map_iff f
  rw [← he]
  exact pullModel e (opModel (nonnegModel Aᵒᵖ))

section Transfer
variable {B D : Type*} [Category* B] [Category* D]

lemma pullIff (e : B ≌ D) (W : MorphismProperty D) [W.RespectsIso] :
    HasModel W ↔ HasModel (W.inverseImage e.functor) := by
  refine ⟨pullModel e, fun h => ?_⟩
  have h' := pullModel e.symm h
  change HasModel ((W.inverseImage e.functor).inverseImage e.inverse) at h'
  rw [W.inverseImage_equivalence_inverse_eq_map_functor e,
    inverseImage_map_eq_of_isEquivalence] at h'
  exact h'

variable {G : D ⥤ B} {F : B ⥤ D} (adj : G ⊣ F) [G.Full] [G.Faithful]

include adj in
/-- Invert the maps sent to isomorphisms by the right adjoint, then invert W.
The unit supplies representatives of every map of W. -/
lemma localize (W : MorphismProperty D) [W.RespectsIso] [W.ContainsIdentities] :
    Nonempty ((W.inverseImage F).Localization ≌ W.Localization) := by
  have := adj.isLocalization'
  have hinv : (W.inverseImage F).IsInvertedBy (F ⋙ W.Q) :=
    fun _ _ f hf => Localization.inverts W.Q W (F.map f) hf
  have hle : (isomorphisms D).inverseImage F ≤ W.inverseImage F :=
    fun _ _ f hf => W.isomorphisms_le_of_containsIdentities (F.map f) hf
  have hmap : W ≤ (W.inverseImage F).map F := by
    intro X Y f hf
    let e : CategoryTheory.Arrow.mk f ≅ CategoryTheory.Arrow.mk (F.map (G.map f)) :=
      ((Functor.mapArrowFunctor _ _).mapIso (asIso adj.unit)).app (CategoryTheory.Arrow.mk f)
    exact ⟨_, _, G.map f, (W.arrow_mk_iso_iff e).mp hf, ⟨e.symm⟩⟩
  have := Functor.IsLocalization.comp (L₁ := F) (L₂ := W.Q)
    (W₁ := (isomorphisms D).inverseImage F) (W₂ := W) _ hinv hle hmap
  exact ⟨Localization.equivalenceFromModel (F ⋙ W.Q) (W.inverseImage F)⟩

include adj in
lemma unitMem (W : MorphismProperty D) [W.RespectsIso] {X Y : D} {f : X ⟶ Y} (hf : W f) :
    W (F.map (G.map f)) :=
  (W.arrow_mk_iso_iff
    (((Functor.mapArrowFunctor _ _).mapIso (asIso adj.unit)).app (CategoryTheory.Arrow.mk f))).mp hf

variable [HasFiniteColimits B] [PreservesColimitsOfShape WalkingSpan F]

include adj in
/-- Factor after applying F, then push the first factor along the counit.
After F the pushout changes the factorization only by isomorphisms. -/
lemma induceFactors (L R : MorphismProperty D) [IsWeakFactorizationSystem L R]
    [L.RespectsIso] [R.RespectsIso] :
    HasFactorization ((R.inverseImage F).llp ⊓ L.inverseImage F) (R.inverseImage F) := by
  refine ⟨fun {X Y} f => ?_⟩
  let d := factorizationData L R (F.map f)
  have w : adj.counit.app X ≫ f = G.map d.i ≫ G.map d.p ≫ adj.counit.app Y := by
    rw [← Category.assoc, ← G.map_comp, d.fac]
    exact (adj.counit.naturality f).symm
  let j := pushout.inl (adj.counit.app X) (G.map d.i)
  let k := pushout.inr (adj.counit.app X) (G.map d.i)
  let q := pushout.desc f (G.map d.p ≫ adj.counit.app Y) w
  have hk : IsIso (F.map k) :=
    ((IsPushout.of_hasPushout (adj.counit.app X) (G.map d.i)).map F).isIso_inr_of_isIso
  have hi : (R.inverseImage F).llp (G.map d.i) := by
    intro U V p hp
    exact (adj.hasLiftingProperty_iff _ _).mpr
      (hasLiftingProperty_of_wfs _ _ d.hi (show R (F.map p) from hp))
  refine ⟨⟨_, j, q, pushout.inl_desc _ _ _, ⟨(R.inverseImage F).llp.pushout_inl _ _ hi, ?_⟩, ?_⟩⟩
  · change L (F.map j)
    rw [← L.cancel_left_of_respectsIso (F.map (adj.counit.app X)), ← F.map_comp,
      show adj.counit.app X ≫ j = G.map d.i ≫ k from pushout.condition, F.map_comp,
      L.cancel_right_of_respectsIso]
    exact unitMem adj L d.hi
  · change R (F.map q)
    rw [← R.cancel_left_of_respectsIso (F.map k), ← F.map_comp,
      show k ≫ q = G.map d.p ≫ adj.counit.app Y from pushout.inr_desc _ _ _,
      F.map_comp, R.cancel_right_of_respectsIso]
    exact unitMem adj R d.hp

include adj in
lemma induce [HasFiniteLimits B] {W : MorphismProperty D} (h : HasModel W) :
    HasModel (W.inverseImage F) := by
  obtain ⟨M, rfl⟩ := h
  change HasModel ((weakEquivalences D).inverseImage F)
  apply recognize _ ((fibrations D).inverseImage F)
  · have := induceFactors adj (trivialCofibrations D) (fibrations D)
    refine ⟨fun f => ?_⟩
    let d := factorizationData
      (((fibrations D).inverseImage F).llp ⊓ (trivialCofibrations D).inverseImage F)
      ((fibrations D).inverseImage F) f
    exact ⟨{ d with hi := ⟨d.hi.1, d.hi.2.2⟩ }⟩
  · have := induceFactors adj (cofibrations D) (trivialFibrations D)
    refine ⟨fun f => ?_⟩
    let d := factorizationData
      (((trivialFibrations D).inverseImage F).llp ⊓ (cofibrations D).inverseImage F)
      ((trivialFibrations D).inverseImage F) f
    exact ⟨{ d with hi := d.hi.1 }⟩

end Transfer

lemma replacement (A : Type*) [Category* A] [Abelian A]
    (C : Type*) [Category* C] (j : SimplexCategory ⥤ C)
    [j.Full] [j.Faithful] [j.IsRightAdjoint] :
    (HasModel (simplicialW A) → HasModel (diagramW A j)) ∧
      Nonempty ((diagramW A j).Localization ≌ (simplicialW A).Localization) := by
  let a := Adjunction.ofIsLeftAdjoint j.op
  let b := a.whiskerLeft A
  have hb : IsIso b.unit := by
    apply +allowSynthFailures NatIso.isIso_of_isIso_app
    intro X
    apply +allowSynthFailures NatIso.isIso_of_isIso_app
    intro Y
    change IsIso (((Functor.leftUnitor X).inv ≫ Functor.whiskerRight a.unit X ≫
      (Functor.associator _ _ X).hom).app Y)
    infer_instance
  have := b.fullyFaithfulLOfIsIsoUnit.full
  have := b.fullyFaithfulLOfIsIsoUnit.faithful
  have : (simplicialW A).RespectsIso := by unfold simplicialW chainW; infer_instance
  have : (simplicialW A).ContainsIdentities := by unfold simplicialW chainW; infer_instance
  exact ⟨fun h => induce b h, localize b _⟩

open HomologicalComplex ComplexShape

lemma missPositive (A : Type*) [Category* A] [Abelian A] (X : A) (hx : ¬ IsZero X) :
    ¬ (intoUnbounded A).EssSurj := by
  intro h
  let W := HomologicalComplex.quasiIso A (up ℤ)
  let H := homologyFunctor A (up ℤ) 1
  have hi : W.IsInvertedBy H := by
    intro K L f hf
    exact (quasiIsoAt_iff_isIso_homologyMap f 1).mp ((show QuasiIso f from hf).quasiIsoAt 1)
  let Y := (single A (up ℤ) 1).obj X
  obtain ⟨K, ⟨e⟩⟩ := h.mem_essImage (W.Q.obj Y)
  let U := K.extend embeddingDownNat
  have hz : IsZero (H.obj U) := CochainComplex.isZero_of_isLE U 0 1
  let iso : H.obj U ≅ H.obj Y :=
    (Localization.fac H hi W.Q).symm.app U ≪≫
      (Localization.lift H hi W.Q).mapIso e ≪≫
      (Localization.fac H hi W.Q).app Y
  exact hx (hz.of_iso (iso ≪≫ singleObjHomologySelfIso (up ℤ) 1 X).symm)

end Replacement

namespace SizeObstruction

universe r

/- A morphism of two parallel families is determined by two small maps.
For the localization we construct a single hom set containing a copy of
the universe of small types. We distinguish roofs by evaluating one
parallel arrow at a time and taking first homology of its mapping cone. -/

section ElementLemmas
open ShortComplex

variable {S T : ShortComplex AddCommGrpCat.{r}}

lemma boundary (x : S.X₂) (h : S.pOpcycles x = 0) : ∃ a : S.X₁, S.f a = x := by
  let P := ShortComplex.mk S.f S.pOpcycles S.f_pOpcycles
  exact P.ab_exact_iff.mp (P.exact_of_g_is_cokernel S.opcyclesIsCokernel) x h

lemma reflect (f : S ⟶ T) (hf : ShortComplex.QuasiIso f) (x : S.X₂) (hx : S.g x = 0)
    (y : T.X₁) (hy : T.f y = f.τ₂ x) : ∃ a : S.X₁, S.f a = x := by
  let u : S.cycles := S.abCyclesIso.inv ⟨x, hx⟩
  have hu : S.iCycles u = x := S.abCyclesIso_inv_apply_iCycles ⟨x, hx⟩
  have hz : (S.homologyπ ≫ homologyMap f ≫ T.homologyι) u = 0 := by
    rw [π_homologyMap_ι, ConcreteCategory.comp_apply, hu, ConcreteCategory.comp_apply,
      ← hy, ← ConcreteCategory.comp_apply, T.f_pOpcycles]
    rfl
  have hz' : S.homologyπ u = 0 := by
    apply (AddCommGrpCat.mono_iff_injective (homologyMap f ≫ T.homologyι)).mp (by infer_instance)
    rw [map_zero]
    exact hz
  apply boundary
  rw [← hu, ← ConcreteCategory.comp_apply, ← homology_π_ι,
    ConcreteCategory.comp_apply, hz', map_zero]

lemma span (f : S ⟶ T) (hf : ShortComplex.QuasiIso f) (y : T.X₂) (hy : T.g y = 0) :
    ∃ (x : S.X₂) (a : T.X₁), S.g x = 0 ∧ T.f a = y - f.τ₂ x := by
  let u : T.cycles := T.abCyclesIso.inv ⟨y, hy⟩
  have hu : T.iCycles u = y := T.abCyclesIso_inv_apply_iCycles ⟨y, hy⟩
  obtain ⟨v, hv⟩ := (AddCommGrpCat.epi_iff_surjective
    (S.homologyπ ≫ homologyMap f)).mp (by infer_instance) (T.homologyπ u)
  have h : T.pOpcycles (f.τ₂ (S.iCycles v)) = T.pOpcycles y := by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← π_homologyMap_ι,
      ← Category.assoc, ConcreteCategory.comp_apply, hv, ← ConcreteCategory.comp_apply,
      homology_π_ι, ConcreteCategory.comp_apply, hu]
  obtain ⟨a, ha⟩ := boundary (S := T) (y - f.τ₂ (S.iCycles v)) (by rw [map_sub, h, sub_self])
  exact ⟨S.iCycles v, a, by rw [← ConcreteCategory.comp_apply, S.iCycles_g]; rfl, ha⟩

end ElementLemmas

abbrev Ch := ChainComplex Families.{r} ℕ
abbrev J := WalkingParallelFamily (Type r)
abbrev src : J.{r} := .zero
abbrev tgt : J.{r} := .one
abbrev edge (i : Type r) : src ⟶ tgt := WalkingParallelFamily.Hom.line i
abbrev atVertex (s : J.{r}) := ((evaluation J.{r} AddCommGrpCat.{r}).obj s).mapHomologicalComplex
  (ComplexShape.down ℕ)

variable {K L : Ch.{r}}

lemma hZero (f : K ⟶ L) (hf : QuasiIso f) (s : J.{r}) :
    ShortComplex.QuasiIso ((HomologicalComplex.shortComplexFunctor' _ _ 1 0 0).map
      ((atVertex s).map f)) :=
  (ChainComplex.quasiIsoAt₀_iff _).mp
    (((HomologicalComplex.quasiIso_iff_evaluation f).mp hf s).quasiIsoAt _)

lemma hOne (f : K ⟶ L) (hf : QuasiIso f) (s : J.{r}) :
    ShortComplex.QuasiIso ((HomologicalComplex.shortComplexFunctor' _ _ 2 1 0).map
      ((atVertex s).map f)) :=
  (quasiIsoAt_iff' _ 2 1 0 (by simp) (by simp)).mp
    (((HomologicalComplex.quasiIso_iff_evaluation f).mp hf s).quasiIsoAt _)

lemma zeroD (K : Ch.{r}) (s : J.{r}) (x : (K.X 0).obj s) : (K.d 0 0).app s x = 0 := by
  rw [K.shape 0 0 (by simp)]
  rfl

lemma hitZero (f : K ⟶ L) (hf : QuasiIso f) (s : J.{r}) (y : (L.X 0).obj s) :
    ∃ (x : (K.X 0).obj s) (a : (L.X 1).obj s),
      (L.d 1 0).app s a = y - (f.f 0).app s x := by
  obtain ⟨x, a, _, ha⟩ := SizeObstruction.span _ (hZero f hf s) y (zeroD L s y)
  exact ⟨x, a, ha⟩

lemma comm (f : K ⟶ L) (s : J.{r}) (m n : ℕ) (x : (K.X m).obj s) :
    (L.d m n).app s ((f.f m).app s x) = (f.f n).app s ((K.d m n).app s x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (f.comm m n) s) x

/-- Lift a boundary in degree zero and match its primitive modulo boundaries.
This uses injectivity on H₀ followed by surjectivity on H₁. -/
lemma step (f : K ⟶ L) (hf : QuasiIso f) (s : J.{r})
    (x : (K.X 0).obj s) (y : (L.X 1).obj s)
    (h : (L.d 1 0).app s y = (f.f 0).app s x) :
    ∃ (a : (K.X 1).obj s) (b : (L.X 2).obj s),
      (K.d 1 0).app s a = x ∧ (L.d 2 1).app s b = y - (f.f 1).app s a := by
  obtain ⟨u, hu⟩ := reflect _ (hZero f hf s) x (zeroD K s x) y h
  change (K.X 1).obj s at u
  change (K.d 1 0).app s u = x at hu
  have hv : (L.d 1 0).app s (y - (f.f 1).app s u) = 0 := by
    rw [map_sub, comm, h, hu, sub_self]
  obtain ⟨v, b, hv', hb⟩ := SizeObstruction.span _ (hOne f hf s) _ hv
  change (K.X 1).obj s at v
  change (K.d 1 0).app s v = 0 at hv'
  refine ⟨u + v, b, by rw [map_add, hu, hv', add_zero], ?_⟩
  rw [map_add, ← sub_sub]
  exact hb

/-- Representatives for first homology of the cone of one of the parallel maps. -/
structure Pair (K : Ch.{r}) (i : Type r) where
  x : (K.X 0).obj src
  y : (K.X 1).obj tgt
  eqn : (K.d 1 0).app tgt y = (K.X 0).map (edge i) x

variable {i : Type r}

def rel (a b : Pair K i) : Prop :=
  ∃ (u : (K.X 1).obj src) (v : (K.X 2).obj tgt),
    (K.d 1 0).app src u = a.x - b.x ∧
    (K.X 1).map (edge i) u + (K.d 2 1).app tgt v = a.y - b.y

def boundaries (K : Ch.{r}) (i : Type r) : Setoid (Pair K i) where
  r := rel
  iseqv := by
    constructor
    · intro a
      exact ⟨0, 0, by simp, by simp⟩
    · rintro a b ⟨u, v, hu, hv⟩
      refine ⟨-u, -v, by rw [map_neg, hu, neg_sub], ?_⟩
      rw [map_neg, map_neg, ← neg_add, hv, neg_sub]
    · rintro a b c ⟨u, v, hu, hv⟩ ⟨x, y, hx, hy⟩
      refine ⟨u + x, v + y, by rw [map_add, hu, hx, sub_add_sub_cancel], ?_⟩
      rw [map_add, map_add, add_add_add_comm, hv, hy, sub_add_sub_cancel]

lemma natural {X Y : Families.{r}} (f : X ⟶ Y) (i : Type r) (x : X.obj src) :
    Y.map (edge i) (f.app src x) = f.app tgt (X.map (edge i) x) :=
  ConcreteCategory.congr_hom (f.naturality (edge i)).symm x

def push (f : K ⟶ L) (a : Pair K i) : Pair L i where
  x := (f.f 0).app src a.x
  y := (f.f 1).app tgt a.y
  eqn := by rw [comm, natural, a.eqn]

lemma respect (f : K ⟶ L) {a b : Pair K i} (h : rel a b) : rel (push f a) (push f b) := by
  obtain ⟨u, v, hu, hv⟩ := h
  refine ⟨(f.f 1).app src u, (f.f 2).app tgt v, ?_, ?_⟩
  · rw [comm, hu, map_sub]; rfl
  · rw [natural, comm, ← map_add, hv, map_sub]; rfl

def detector (i : Type r) : Ch.{r} ⥤ Type r where
  obj K := Quotient (boundaries K i)
  map {K L} f := TypeCat.ofHom (Quotient.map (sa := boundaries K i) (sb := boundaries L i)
    (push f) (fun a b h => respect f (a := a) (b := b) h))
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro x
    induction x using Quotient.inductionOn with
    | _ a => rfl
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    induction x using Quotient.inductionOn with
    | _ a => rfl

lemma reflectRel (f : K ⟶ L) (hf : QuasiIso f) {a b : Pair K i}
    (h : rel (push f a) (push f b)) : rel a b := by
  obtain ⟨u, v, hu, hv⟩ := h
  dsimp only [push] at hu hv
  rw [← map_sub] at hu hv
  obtain ⟨c, d, hc, hd⟩ := step f hf src _ _ hu
  let z := a.y - b.y - (K.X 1).map (edge i) c
  have hz : (K.d 1 0).app tgt z = 0 := by
    unfold z
    rw [map_sub, map_sub, a.eqn, b.eqn, ← natural, hc, map_sub, sub_self]
  have hv' : (L.d 2 1).app tgt ((L.X 2).map (edge i) d + v) = (f.f 1).app tgt z := by
    unfold z
    rw [map_add, ← natural, hd, map_sub, natural, map_sub, ← hv]
    abel
  obtain ⟨e, he⟩ := reflect _ (hOne f hf tgt) z hz _ hv'
  change (K.d 2 1).app tgt e = z at he
  exact ⟨c, e, hc, by rw [he]; unfold z; abel⟩

lemma hitPair (f : K ⟶ L) (hf : QuasiIso f) (a : Pair L i) :
    ∃ b : Pair K i, rel a (push f b) := by
  obtain ⟨x, u, hu⟩ := hitZero f hf src a.x
  have hy : (L.d 1 0).app tgt (a.y - (L.X 1).map (edge i) u) =
      (f.f 0).app tgt ((K.X 0).map (edge i) x) := by
    rw [map_sub, a.eqn, ← natural, hu, map_sub, natural, sub_sub_cancel]
  obtain ⟨y, v, h, hv⟩ := step f hf tgt _ _ hy
  refine ⟨⟨x, y, h⟩, u, v, hu, ?_⟩
  dsimp only [push]
  rw [hv]
  abel

lemma inverts (i : Type r) : (chainW Families.{r}).IsInvertedBy (detector i) := by
  intro K L f hf
  rw [isIso_iff_bijective]
  constructor
  · intro a b
    induction a, b using Quotient.inductionOn₂ with
    | _ a b =>
      intro h
      apply Quotient.sound
      exact reflectRel f hf (a := a) (b := b)
        (Quotient.exact (s := boundaries L i) h)
  · intro a
    induction a using Quotient.inductionOn with
    | _ a =>
      obtain ⟨b, hb⟩ := hitPair f hf a
      exact ⟨Quotient.mk (boundaries K i) b, (Quotient.sound (s := boundaries L i) hb).symm⟩


/- For a family w of endomorphisms of the integers, the middle complex
has the integers in degree zero at the first vertex and the contractible
identity differential in degrees one and zero at the second vertex.
Its parallel arrows in degree zero are the given maps w. -/

abbrev Z := AddCommGrpCat.of (ULift.{r} ℤ)
abbrev O := AddCommGrpCat.of (Fin 0 → ULift.{r} ℤ)
abbrev right : Families.{r} := parallelFamily (fun _ : Type r => (0 : O ⟶ Z))
abbrev middle (w : Type r → (Z ⟶ Z)) : Families.{r} := parallelFamily w

def incl (w : Type r → (Z ⟶ Z)) : right ⟶ middle w where
  app s := match s with
    | .zero => 0
    | .one => 𝟙 Z
  naturality := by
    rintro _ _ (_ | i)
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · change (0 : O ⟶ Z) ≫ 𝟙 Z = 0 ≫ w i
      simp

def proj (w : Type r → (Z ⟶ Z)) : middle w ⟶ middle 0 where
  app s := match s with
    | .zero => 𝟙 Z
    | .one => 0
  naturality := by
    rintro _ _ (_ | i)
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · change w i ≫ 0 = 𝟙 Z ≫ (0 : Z ⟶ Z)
      simp

abbrev nilRep : Families.{r} := parallelFamily (fun _ : Type r => (0 : O ⟶ O))

abbrev terms (B : Families.{r}) : ℕ → Families.{r}
  | 0 => B
  | 1 => right
  | _ + 2 => nilRep

abbrev diff {B : Families.{r}} (d : right ⟶ B) : ∀ n : ℕ, terms B (n + 1) ⟶ terms B n
  | 0 => d
  | _ + 1 => 0

abbrev two {B : Families.{r}} (d : right ⟶ B) : Ch.{r} :=
  ChainComplex.of (terms B) (diff d) (fun _ => zero_comp)

lemma d0 {B : Families.{r}} (d : right ⟶ B) : (two d).d 1 0 = d :=
  ChainComplex.of_d (terms B) (diff d) 0

lemma d1 {B : Families.{r}} (d : right ⟶ B) : (two d).d 2 1 = 0 :=
  ChainComplex.of_d (terms B) (diff d) 1

def leftLeg (w : Type r → (Z ⟶ Z)) : two (incl w) ⟶ two (incl 0) :=
  ChainComplex.ofHom (fun
    | 0 => proj w
    | _ + 1 => 0) (by
      intro n
      cases n with
      | zero =>
        change (0 : right ⟶ right) ≫ _ = (two (incl w)).d 1 0 ≫ proj w
        rw [zero_comp, d0]
        apply NatTrans.ext
        funext s
        cases s
        · exact zero_comp.symm
        · exact comp_zero.symm
      | succ n => rw [zero_comp, comp_zero])

abbrev target := two (0 : right ⟶ nilRep)

def rightLeg (w : Type r → (Z ⟶ Z)) : two (incl w) ⟶ target :=
  ChainComplex.ofHom (fun
    | 0 => 0
    | 1 => 𝟙 right
    | _ + 2 => 0) (by
      intro n
      match n with
      | 0 =>
        change 𝟙 right ≫ target.d 1 0 = _ ≫ (0 : middle w ⟶ nilRep)
        rw [comp_zero, d0, comp_zero]
      | 1 =>
        change 0 ≫ target.d 2 1 = (two (incl w)).d 2 1 ≫ 𝟙 right
        rw [zero_comp, d1, zero_comp]
      | n + 2 => simp)

lemma diskExact (w : Type r → (Z ⟶ Z)) (n : ℕ) :
    ((atVertex tgt).obj (two (incl w))).ExactAt n := by
  let C := (atVertex tgt).obj (two (incl w))
  have hd : C.d 1 0 = 𝟙 Z := by
    change ((two (incl w)).d 1 0).app tgt = 𝟙 Z
    rw [d0]
    rfl
  match n with
  | 0 =>
    rw [C.exactAt_iff' 1 0 0 (by simp) (by simp), ShortComplex.ab_exact_iff]
    intro x _
    exact ⟨x, by change C.d 1 0 x = x; rw [hd]; rfl⟩
  | 1 =>
    rw [C.exactAt_iff' 2 1 0 (by simp) (by simp), ShortComplex.ab_exact_iff]
    intro x hx
    change C.d 1 0 x = 0 at hx
    rw [hd] at hx
    change x = 0 at hx
    exact ⟨0, by rw [map_zero, hx]⟩
  | n + 2 =>
    rw [HomologicalComplex.exactAt_iff, ShortComplex.ab_exact_iff]
    intro x _
    refine ⟨0, ?_⟩
    change (_ : O) = _
    exact Subsingleton.elim _ _

lemma leftWeak (w : Type r → (Z ⟶ Z)) : QuasiIso (leftLeg w) := by
  rw [HomologicalComplex.quasiIso_iff_evaluation]
  intro s
  cases s with
  | zero =>
    have : ∀ n, IsIso (((atVertex src).map (leftLeg w)).f n) := by
      intro n
      match n with
      | 0 => exact inferInstanceAs (IsIso (𝟙 Z))
      | 1 | _ + 2 =>
        change IsIso (0 : O ⟶ O)
        have hz : (0 : O ⟶ O) = 𝟙 O := by
          apply ConcreteCategory.hom_ext
          intro
          exact Subsingleton.elim _ _
        rw [hz]
        infer_instance
    have := HomologicalComplex.Hom.isIso_of_components ((atVertex src).map (leftLeg w))
    exact quasiIso_of_isIso ((atVertex src).map (leftLeg w))
  | one =>
    refine ⟨fun n => ?_⟩
    exact (quasiIsoAt_iff_exactAt ((atVertex tgt).map (leftLeg w)) n (diskExact w n)).mpr
      (diskExact 0 n)


abbrev W := chainW Families.{r}
abbrev source := two (incl 0)

def roof (w : Type r → (Z ⟶ Z)) : W.Q.obj source ⟶ W.Q.obj target :=
  (Localization.isoOfHom W.Q W (leftLeg w) (leftWeak w)).inv ≫ W.Q.map (rightLeg w)

/-- Transport a localized arrow to its action on the cone homology sets. -/
def action (i : Type r) (g : W.Q.obj source ⟶ W.Q.obj target) :
    (detector i).obj source ⟶ (detector i).obj target :=
  (Localization.fac (detector i) (inverts i) W.Q).inv.app source ≫
    (Localization.lift (detector i) (inverts i) W.Q).map g ≫
    (Localization.fac (detector i) (inverts i) W.Q).hom.app target

lemma actionRoof (i : Type r) (w : Type r → (Z ⟶ Z)) :
    (detector i).map (leftLeg w) ≫ action i (roof w) = (detector i).map (rightLeg w) := by
  let H := Localization.lift (detector i) (inverts i) W.Q
  let e : W.Q ⋙ H ≅ detector i := Localization.fac _ (inverts i) W.Q
  change _ ≫ e.inv.app source ≫ H.map (roof w) ≫ e.hom.app target = _
  have hw : W.Q.map (leftLeg w) ≫ roof w = W.Q.map (rightLeg w) := by
    unfold roof
    erw [← Category.assoc, Localization.isoOfHom_hom_inv_id, Category.id_comp]
  rw [← Category.assoc, e.inv.naturality, Category.assoc, Functor.comp_map,
    ← Category.assoc (H.map _), ← H.map_comp, hw]
  change e.inv.app _ ≫ (W.Q ⋙ H).map (rightLeg w) ≫ e.hom.app target = _
  rw [e.hom.naturality, Iso.inv_hom_id_app_assoc]

def witness (i : Type r) (w : Type r → (Z ⟶ Z)) : Pair (two (incl w)) i where
  x := (1 : ULift.{r} ℤ)
  y := (w i) (1 : ULift.{r} ℤ)
  eqn := by rw [d0]; rfl

/-- The pair (1, wᵢ(1)) maps to the same source class for every w.
In the target its second component survives without any indeterminacy. -/
lemma recover (i : Type r) (w v : Type r → (Z ⟶ Z)) (h : roof w = roof v) :
    (w i) (1 : ULift.{r} ℤ) = (v i) (1 : ULift.{r} ℤ) := by
  let a := witness i w
  let b := witness i v
  let x := Quotient.mk (boundaries _ i) a
  let y := Quotient.mk (boundaries _ i) b
  have ht : (detector i).map (rightLeg w) x = (detector i).map (rightLeg v) y := by
    rw [← actionRoof, ← actionRoof i v, h]
    rfl
  have hr : rel (push (rightLeg w) a) (push (rightLeg v) b) :=
    Quotient.exact (s := boundaries target i) ht
  obtain ⟨u, z, _, hz⟩ := hr
  rw [d1] at hz
  change (0 : ULift.{r} ℤ) + 0 = (w i) (1 : ULift.{r} ℤ) - (v i) (1 : ULift.{r} ℤ) at hz
  exact sub_eq_zero.mp (by simpa using hz.symm)

open Classical in
def marker (i j : Type r) : Z ⟶ Z := if j = i then 𝟙 Z else 0

lemma large : ¬ LocallySmall.{r} W.{r}.Localization := by
  intro h
  have inj : Function.Injective (fun i : Type r => roof (marker i)) := by
    intro i j hij
    by_contra hneq
    have he := recover i (marker i) (marker j) hij
    simp only [marker, if_neg hneq] at he
    exact one_ne_zero (α := ULift.{r} ℤ) he
  exact not_small_type.{r, r} (small_of_injective inj)

lemma smallFamilies : LocallySmall.{r} Families.{r} := by
  constructor
  intro X Y
  let ev : (X ⟶ Y) → (X.obj src ⟶ Y.obj src) × (X.obj tgt ⟶ Y.obj tgt) :=
    fun f => (f.app src, f.app tgt)
  apply small_of_injective (f := ev)
  intro f g h
  apply NatTrans.ext
  funext s
  cases s
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

lemma smallCh : LocallySmall.{r} Ch.{r} := by
  have := smallFamilies.{r}
  constructor
  intro X Y
  let ev : (X ⟶ Y) → ∀ n, X.X n ⟶ Y.X n := fun f => f.f
  apply small_of_injective (f := ev)
  intro f g h
  exact HomologicalComplex.hom_ext _ _ (fun n => congrFun h n)

lemma smallDiagrams (C : Type r) [Category* C] :
    LocallySmall.{r} (Cᵒᵖ ⥤ Families.{r}) := by
  have := smallFamilies.{r}
  constructor
  intro X Y
  let ev : (X ⟶ Y) → ∀ c, X.obj c ⟶ Y.obj c := fun f => f.app
  apply small_of_injective (f := ev)
  intro f g h
  exact NatTrans.ext h

lemma smallHo {B : Type*} [Category* B] [LocallySmall.{r} B] (M : ModelCategory B) :
    LocallySmall.{r} M.categoryWithWeakEquivalences.weakEquivalences.Localization := by
  change LocallySmall.{r} (weakEquivalences B).Localization
  exact HomotopicalAlgebra.locallySmall_of_isLocalization (C := B) (weakEquivalences B).Q

lemma noChain : ¬ HasModel W.{r} := by
  rintro ⟨M, h⟩
  have := smallCh.{r}
  apply large
  rw [← h]
  exact smallHo M

lemma noDiagrams (C : Type r) [Category* C] (M : ModelCategory (Cᵒᵖ ⥤ Families.{r})) :
    ¬ Nonempty (M.categoryWithWeakEquivalences.weakEquivalences.Localization ≌ W.{r}.Localization) := by
  have := smallDiagrams C
  rintro ⟨e⟩
  exact large ((locallySmall_congr e).mp (smallHo M))

end SizeObstruction
end

open Replacement

open Thinning

lemma oddModelsOfSplit (B : Type*) [Category* B] [IsIdempotentComplete B] :
    oddModels B := by
  have := restrictOdd B
  let E := (oddRes B).asEquivalence.symm
  refine ⟨E, rfl, fun M => ?_⟩
  obtain ⟨N, hN⟩ := transport E M
  refine ⟨N, hN, ?_⟩
  rw [hN.2.2]
  exact localize E.symm.toAdjunction (weakEquivalences _)

lemma setsSplit : IsIdempotentComplete (Type*) := by
  apply (Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent _).2
  intro X p _
  infer_instance

theorem OMA.solution : type_of% @OMA.S_mo_225893.main := by
  intro A _ _
  let e : SimplicialObject A ≌ ChainComplex A ℕ := Abelian.DoldKan.equivalence
  have : (chainW A).RespectsIso := by unfold chainW; infer_instance
  have : (chainW A).ContainsIdentities := by unfold chainW; infer_instance
  have : (simplicialW A).RespectsIso := by unfold simplicialW; infer_instance
  have : (simplicialW A).ContainsIdentities := by unfold simplicialW; infer_instance
  have models : HasModel (chainW A) ↔ HasModel (simplicialW A) := pullIff e _
  have := setsSplit
  have := restrictOdd A
  let E := (oddRes A).asEquivalence.symm
  refine ⟨noFull, oddModelsOfSplit _, oddModelsOfSplit _,
    ⟨E, rfl, ?_, localize E.symm.toAdjunction _⟩, ?_, transport e, models,
    localize e.symm.toAdjunction _, (fun C _ j _ _ _ => replacement A C j),
    missPositive A, SizeObstruction.smallFamilies, SizeObstruction.large,
    SizeObstruction.noChain, fun C _ => SizeObstruction.noDiagrams C⟩
  · intro h
    have hc := chainModel A
    have hs := models.mp hc
    exact ⟨pullModel E hs, hs, hc⟩
  · intro C _ j _ _ h
    have hopp : ∀ Y : SimplexCategoryᵒᵖ,
        ∃ (X : Cᵒᵖ) (i : Y ⟶ j.op.obj X) (r : j.op.obj X ⟶ Y), i ≫ r = 𝟙 Y := by
      intro Y
      obtain ⟨X, i, r, hir⟩ := h Y.unop
      exact ⟨Opposite.op X, r.op, i.op, congrArg Quiver.Hom.op hir⟩
    exact ⟨restriction j.op hopp _, restriction j.op hopp _⟩
