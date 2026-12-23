import OMAStatements.S_mo_45152
import Mathlib.Algebra.Homology.Double

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open HomologicalComplex CochainComplex
open scoped ZeroObject

noncomputable section

namespace OMA.S_mo_45152.Proof

private abbrev Qv : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
private abbrev V (n : ℤ) : B := (single _ (ComplexShape.up ℤ) n).obj Qv

private lemma rel (n : ℤ) : (ComplexShape.up ℤ).Rel n (n + 1) := rfl
private abbrev D (n : ℤ) : B := double (𝟙 Qv) (rel n)

private def diskEquiv (n : ℤ) (K : B) : (D n ⟶ K) ≃ (Qv ⟶ K.X n) :=
  (evalCompCoyonedaCorepresentableByDoubleId (rel n) (by omega) Qv).homEquiv

private lemma diskEquiv_natural (n : ℤ) {K L : B} (f : D n ⟶ K) (g : K ⟶ L) :
    diskEquiv n L (f ≫ g) = diskEquiv n K f ≫ g.f n :=
  (evalCompCoyonedaCorepresentableByDoubleId (rel n) (by omega) Qv).homEquiv_comp g f

private lemma diskEquiv_apply (n : ℤ) {K : B} (f : D n ⟶ K) :
    diskEquiv n K f = (doubleXIso₀ (𝟙 Qv) (rel n)).inv ≫ f.f n := rfl

private def p : D 0 ⟶ V 0 :=
  (diskEquiv 0 (V 0)).symm (singleObjXSelf _ 0 Qv).inv

private def u : D 1 ⟶ D 0 :=
  (diskEquiv 1 (D 0)).symm (doubleXIso₁ (𝟙 Qv) (rel 0) (by decide)).inv

private def x : V 2 ⟶ D 1 :=
  mkHomFromSingle (doubleXIso₁ (𝟙 Qv) (rel 1) (by decide)).inv
    (fun k _ => by rw [double_d_eq_zero₀ _ _ _ _ (by decide), comp_zero])

private lemma x_ne : x ≠ 0 := by
  intro h
  have hh := congrArg (fun f : V 2 ⟶ D 1 => f.f 2) h
  rw [show x.f 2 = (singleObjXSelf _ 2 Qv).hom ≫
    (doubleXIso₁ (𝟙 Qv) (rel 1) (by decide)).inv from mkHomFromSingle_f _ _] at hh
  have hh' : (𝟙 Qv : Qv ⟶ Qv) = 0 := by
    simpa using congrArg (fun f => (singleObjXSelf _ 2 Qv).inv ≫ f ≫
      (doubleXIso₁ (𝟙 Qv) (rel 1) (by decide)).hom) hh
  have hh'' := congrArg (fun f : Qv ⟶ Qv => f (1 : ℚ)) hh'
  change (1 : ℚ) = 0 at hh''
  exact one_ne_zero hh''

private lemma disk_vanish (n : ℤ) {K : B} (h : IsZero (K.X n)) (f : D n ⟶ K) :
    f = 0 :=
  (diskEquiv n K).injective (h.eq_of_tgt _ _)

private lemma inner_bij (n : ℤ) {K L : B} (g : K ⟶ L) [IsIso (g.f n)] :
    Function.Bijective (fun f : D n ⟶ K => f ≫ g) := by
  let e := (diskEquiv n K).trans
    (((asIso (g.f n)).homToEquiv (Z := Qv)).trans (diskEquiv n L).symm)
  convert e.bijective using 1
  funext f
  apply (diskEquiv n L).injective
  simp [e, diskEquiv_natural, Iso.homToEquiv]

private lemma p_bij : Function.Bijective (fun f : D 0 ⟶ D 0 => f ≫ p) := by
  have h : p.f 0 = (doubleXIso₀ (𝟙 Qv) (rel 0)).hom ≫ (singleObjXSelf _ 0 Qv).inv := by
    have hh := (diskEquiv 0 (V 0)).apply_symm_apply (singleObjXSelf _ 0 Qv).inv
    change diskEquiv 0 (V 0) p = _ at hh
    rw [diskEquiv_apply] at hh
    simpa using congrArg (fun f => (doubleXIso₀ (𝟙 Qv) (rel 0)).hom ≫ f) hh
  have : IsIso (p.f 0) := by rw [h]; infer_instance
  exact inner_bij 0 p

private lemma u_bij : Function.Bijective (fun f : D 1 ⟶ D 1 => f ≫ u) := by
  have h : u.f 1 = (doubleXIso₀ (𝟙 Qv) (rel 1)).hom ≫
      (doubleXIso₁ (𝟙 Qv) (rel 0) (by decide)).inv := by
    have hh := (diskEquiv 1 (D 0)).apply_symm_apply (doubleXIso₁ (𝟙 Qv) (rel 0) (by decide)).inv
    change diskEquiv 1 (D 0) u = _ at hh
    rw [diskEquiv_apply] at hh
    simpa using congrArg (fun f => (doubleXIso₀ (𝟙 Qv) (rel 1)).hom ≫ f) hh
  have : IsIso (u.f 1) := by rw [h]; infer_instance
  exact inner_bij 1 u

private lemma x_vanish (f : V 2 ⟶ D 0) : f = 0 := by
  apply from_single_hom_ext
  exact (isZero_double_X (𝟙 Qv) (rel 0) 2 (by decide) (by decide)).eq_of_tgt _ _

private abbrev S (n : ℤ) (A : B) : CochainComplex B ℤ :=
  (single B (ComplexShape.up ℤ) n).obj A

private def stalkMap (n : ℤ) {A C : B} (f : A ⟶ C) : stalk n A ⟶ stalk n C :=
  ObjectProperty.homMk (q.map ((single B (ComplexShape.up ℤ) n).map f))

private lemma stalkMap_comp (n : ℤ) {A C E : B} (f : A ⟶ C) (g : C ⟶ E) :
    stalkMap n (f ≫ g) = stalkMap n f ≫ stalkMap n g := by
  apply bounded.ι.map_injective
  change q.map ((single B (ComplexShape.up ℤ) n).map (f ≫ g)) = _
  simp only [Functor.map_comp]
  rfl

private lemma stalkMap_zero (n : ℤ) {A C : B} : stalkMap n (0 : A ⟶ C) = 0 := by
  apply bounded.ι.map_injective
  change q.map ((single B (ComplexShape.up ℤ) n).map (0 : A ⟶ C)) = 0
  simp

private lemma stalkMap_bij (n : ℤ) (A C : B) :
    Function.Bijective (stalkMap n : (A ⟶ C) → _) := by
  let F := single B (ComplexShape.up ℤ) n
  constructor
  · intro f g h
    apply F.map_injective
    have hh := HomotopyCategory.homotopyOfEq (F.map f) (F.map g) (congrArg (fun h => h.hom) h)
    apply HomologicalComplex.Hom.ext
    funext i
    simpa [F] using hh.comm i
  · intro f
    obtain ⟨g, hg⟩ := q.map_surjective f.hom
    obtain ⟨k, rfl⟩ := F.map_surjective g
    exact ⟨k, by ext; exact hg⟩

private lemma stalk_vanish {n m : ℤ} {A C : B} (h : n ≠ m)
    (f : stalk n A ⟶ stalk m C) : f = 0 := by
  obtain ⟨g, hg⟩ := q.map_surjective f.hom
  have hh : g = 0 := by
    apply from_single_hom_ext
    exact (isZero_single_obj_X _ _ _ _ h).eq_of_tgt _ _
  apply bounded.ι.map_injective
  change f.hom = 0
  rw [← hg, hh]
  exact q.map_zero _ _

private def stalkShift (n a : ℤ) (A : B) : (stalk (a + n) A)⟦a⟧ ≅ stalk n A :=
  ObjectProperty.isoMk bounded (((bounded.ι.commShiftIso a).app (stalk (a + n) A)) ≪≫ (by
    change (q.obj (S (a + n) A))⟦a⟧ ≅ q.obj (S n A)
    rw [HomotopyCategory.shift_quotient_obj]
    exact q.mapIso (((CochainComplex.singleFunctors B).shiftIso a n (a + n) rfl).app A)))

private def post (T : Kb) {A C : Kb} (g : A ⟶ C) (f : T ⟶ A) : T ⟶ C := f ≫ g

private def allBij (A : B) {U W : Kb} (g : U ⟶ W) : Prop :=
  ∀ n : ℤ, Function.Bijective (post (stalk n A) g)

private def allZero (A : B) (U : Kb) : Prop :=
  ∀ (n : ℤ) (f : stalk n A ⟶ U), f = 0

private lemma allZero_stalk {A C : B} {j : ℤ} (h : ∀ f : A ⟶ C, f = 0) :
    allZero A (stalk j C) := by
  intro n f
  by_cases hn : n = j
  · subst n
    obtain ⟨g, rfl⟩ := (stalkMap_bij j A C).surjective f
    rw [h g, stalkMap_zero]
  · exact stalk_vanish hn f

private lemma allBij_stalk {A U W : B} (g : U ⟶ W)
    (h : Function.Bijective (fun f : A ⟶ U => f ≫ g)) :
    allBij A (stalkMap 0 g) := by
  intro n
  by_cases hn : n = 0
  · subst n
    let eu := Equiv.ofBijective _ (stalkMap_bij 0 A U)
    let ew := Equiv.ofBijective _ (stalkMap_bij 0 A W)
    let e := eu.symm.trans ((Equiv.ofBijective _ h).trans ew)
    convert e.bijective using 1
    funext f
    obtain ⟨k, rfl⟩ := eu.surjective f
    change eu k ≫ stalkMap 0 g = ew (eu.symm (eu k) ≫ g)
    rw [eu.symm_apply_apply]
    exact (stalkMap_comp 0 k g).symm
  · constructor
    · intro f f' _
      rw [stalk_vanish hn f, stalk_vanish hn f']
    · intro f
      exact ⟨0, by rw [stalk_vanish hn f]; exact zero_comp⟩

private def shiftHomEquiv (n a : ℤ) (A : B) (U : Kb) :
    (stalk (a + n) A ⟶ U) ≃ (stalk n A ⟶ U⟦a⟧) :=
  ((shiftEquiv Kb a).fullyFaithfulFunctor.homEquiv).trans ((stalkShift n a A).homFromEquiv)

private lemma shiftHomEquiv_comp (n a : ℤ) (A : B) {U W : Kb}
    (f : stalk (a + n) A ⟶ U) (g : U ⟶ W) :
    shiftHomEquiv n a A W (f ≫ g) = shiftHomEquiv n a A U f ≫ g⟦a⟧' := by
  change (stalkShift n a A).inv ≫ (f ≫ g)⟦a⟧' =
    ((stalkShift n a A).inv ≫ f⟦a⟧') ≫ g⟦a⟧'
  simp [Category.assoc]

private lemma allBij_shift {A : B} {U W : Kb} {g : U ⟶ W} (h : allBij A g) (a : ℤ) :
    allBij A (g⟦a⟧') := by
  intro n
  let eu := shiftHomEquiv n a A U
  let ew := shiftHomEquiv n a A W
  let e := eu.symm.trans ((Equiv.ofBijective _ (h (a + n))).trans ew)
  convert e.bijective using 1
  funext f
  obtain ⟨k, rfl⟩ := eu.surjective f
  change eu k ≫ g⟦a⟧' = ew (eu.symm (eu k) ≫ g)
  rw [eu.symm_apply_apply]
  exact (shiftHomEquiv_comp n a A k g).symm

private lemma allZero_shift {A : B} {U : Kb} (h : allZero A U) (a : ℤ) :
    allZero A (U⟦a⟧) := by
  intro n f
  obtain ⟨g, rfl⟩ := (shiftHomEquiv n a A U).surjective f
  rw [h _ g]
  change (stalkShift n a A).inv ≫ (0 : stalk (a + n) A ⟶ U)⟦a⟧' = 0
  simp

private lemma cone_zero {A : B} {U Y Z : Kb} {g : U ⟶ Y} {v : Y ⟶ Z} {h : Z ⟶ U⟦(1 : ℤ)⟧}
    (ht : Triangle.mk g v h ∈ distTriang Kb) (hf : allBij A g) : allZero A Z := by
  intro n f
  let T := Triangle.mk g v h
  have hc : (f ≫ h) ≫ g⟦(1 : ℤ)⟧' = 0 := by
    have hh : h ≫ g⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ T ht
    rw [Category.assoc, hh, comp_zero]
  have hz : f ≫ h = 0 := (allBij_shift hf 1 n).injective (by simpa [post] using hc)
  obtain ⟨(k : stalk n A ⟶ Y), hk⟩ := T.coyoneda_exact₃ ht f hz
  obtain ⟨l, hl⟩ := (hf n).surjective k
  change l ≫ g = k at hl
  change f = k ≫ v at hk
  have hh : g ≫ v = 0 := comp_distTriang_mor_zero₁₂ T ht
  rw [hk, ← hl, Category.assoc, hh, comp_zero]

private lemma cone_bij {A : B} {U Y Z : Kb} {g : U ⟶ Y} {v : Y ⟶ Z} {h : Z ⟶ U⟦(1 : ℤ)⟧}
    (ht : Triangle.mk g v h ∈ distTriang Kb) (hf : allZero A Y) : allBij A h := by
  intro n
  let T := Triangle.mk g v h
  constructor
  · intro f f' he
    have hz : (f - f') ≫ h = 0 := by simpa [post, Preadditive.sub_comp] using sub_eq_zero.mpr he
    obtain ⟨(k : stalk n A ⟶ Y), hk⟩ := T.coyoneda_exact₃ ht (f - f') hz
    change f - f' = k ≫ v at hk
    exact sub_eq_zero.mp (by simpa [hf n k] using hk)
  · intro f
    obtain ⟨k, hk⟩ := T.coyoneda_exact₁ ht f (allZero_shift hf 1 n _)
    exact ⟨k, hk.symm⟩

private lemma allBij_of_zero {A : B} {U W : Kb} (g : U ⟶ W) (hU : allZero A U) (hW : allZero A W) :
    allBij A g := by
  intro n
  constructor
  · intro f f' _
    rw [hU n f, hU n f']
  · intro f
    exact ⟨0, by rw [hW n f]; exact zero_comp⟩

private abbrev G : ObjectProperty Kb :=
  cones (0 : (0 : B) ⟶ D 0) (0 : (0 : B) ⟶ D 1)

private abbrev P : ObjectProperty Kb := G.triangEnvelope

private lemma zero_stalk : IsZero (stalk 0 (0 : B)) := by
  apply IsZero.of_full_of_faithful_of_isZero bounded.ι
  exact q.map_isZero ((single B (ComplexShape.up ℤ) 0).map_isZero (isZero_zero B))

private lemma generator {C : Kb} (hC : G C) :
    Nonempty (stalk 0 (D 0) ≅ C) ∨ Nonempty (stalk 0 (D 1) ≅ C) := by
  rcases hC with ⟨g, h, ht⟩ | ⟨g, h, ht⟩
  · have : IsIso g := (Triangle.isZero₁_iff_isIso₂ _ ht).mp zero_stalk
    exact Or.inl ⟨asIso g⟩
  · have : IsIso g := (Triangle.isZero₁_iff_isIso₂ _ ht).mp zero_stalk
    exact Or.inr ⟨asIso g⟩

private lemma generators_mem : P (stalk 0 (D 0)) ∧ P (stalk 0 (D 1)) := by
  constructor
  · obtain ⟨C, g, h, ht⟩ := distinguished_cocone_triangle (stalkMap 0 (0 : (0 : B) ⟶ D 0))
    have : IsIso g := (Triangle.isZero₁_iff_isIso₂ _ ht).mp zero_stalk
    exact P.prop_of_iso (asIso g).symm (G.le_triangEnvelope _ (Or.inl ⟨g, h, ht⟩))
  · obtain ⟨C, g, h, ht⟩ := distinguished_cocone_triangle (stalkMap 0 (0 : (0 : B) ⟶ D 1))
    have : IsIso g := (Triangle.isZero₁_iff_isIso₂ _ ht).mp zero_stalk
    exact P.prop_of_iso (asIso g).symm (G.le_triangEnvelope _ (Or.inr ⟨g, h, ht⟩))

private def atObj (Z : Kb) : ObjectProperty Kb := fun U => U = Z

private lemma localTarget {Z : Kb} (h₀ : allZero (D 0) Z) (h₁ : allZero (D 1) Z) :
    P.rightOrthogonal Z := by
  let R := (atObj Z).shiftClosure ℤ
  have hr : R Z := (atObj Z).le_shiftClosure Z rfl
  have : R.leftOrthogonal.IsStableUnderRetracts := ⟨by
    intro X Y r h W f hw
    have hh := h (r.r ≫ f) hw
    simpa [← Category.assoc] using congrArg (fun k => r.i ≫ k) hh⟩
  have hle : P ≤ R.leftOrthogonal := (G.triangEnvelope_le_iff).mpr (by
    intro C hc W f hw
    obtain ⟨W', a, e, he⟩ := hw
    change W' = Z at he
    subst W'
    have hh : ∀ {A : B}, allZero A Z → (stalk 0 A ≅ C) → f = 0 := by
      intro A hz j
      have hh := allZero_shift hz a 0 (j.hom ≫ f ≫ e.hom)
      calc
        f = j.inv ≫ (j.hom ≫ f ≫ e.hom) ≫ e.inv := by simp
        _ = 0 := by simp [hh]
    rcases generator hc with ⟨⟨j⟩⟩ | ⟨⟨j⟩⟩
    · exact hh h₀ j
    · exact hh h₁ j)
  exact fun _ f hf => hle _ hf f hr

private lemma invert_second {T : Triangle Kb} (ht : T ∈ distTriang Kb)
    (h : P T.obj₁) : IsIso (P.trW.Q.map T.mor₂) := by
  exact P.trW.Q_inverts _ (ObjectProperty.trW.mk P (rot_of_distTriang T ht) (P.le_shift 1 _ h))

private lemma witness :
    ∃ f : P.trW.Q.obj ((stalk 0 (V 2))⟦(2 : ℤ)⟧) ⟶ P.trW.Q.obj (stalk 0 (V 0)), f ≠ 0 := by
  let g := stalkMap 0 p
  let u' := stalkMap 0 u
  obtain ⟨Z₁, v, h, ht⟩ := distinguished_cocone_triangle g
  let T₁ := Triangle.mk g v h
  have h₀Y : allZero (D 0) Z₁ := cone_zero ht (allBij_stalk p p_bij)
  have h₁Y : allZero (D 1) (stalk 0 (V 0)) := allZero_stalk
    (disk_vanish 1 (isZero_single_obj_X _ _ _ _ (by decide)))
  have hb : allBij (D 1) h := cone_bij ht h₁Y
  let e := stalkShift (-1) 1 (D 1)
  obtain ⟨k', hk'⟩ := (hb (-1)).surjective (e.inv ≫ u'⟦(1 : ℤ)⟧')
  let k := e.hom ≫ k'
  have hk : k ≫ h = u'⟦(1 : ℤ)⟧' := by
    change k' ≫ h = e.inv ≫ u'⟦(1 : ℤ)⟧' at hk'
    simp [k, Category.assoc, hk']
  have hb' : allBij (D 1) k := by
    intro n
    have hu := allBij_shift (allBij_stalk u u_bij) 1 n
    constructor
    · intro a b hab
      apply hu.injective
      simpa only [post, Category.assoc, hk] using congrArg (fun c => c ≫ h) hab
    · intro a
      obtain ⟨b, hb'⟩ := hu.surjective (a ≫ h)
      refine ⟨b, (hb n).injective ?_⟩
      change b ≫ u'⟦(1 : ℤ)⟧' = a ≫ h at hb'
      simpa only [post, Category.assoc, hk] using hb'
  obtain ⟨Z₂, w, j, ht₂⟩ := distinguished_cocone_triangle k
  let T₂ := Triangle.mk k w j
  have h₀Z : allZero (D 0) Z₂ := cone_zero ht₂ (allBij_of_zero k
    (allZero_shift (allZero_stalk (disk_vanish 0
      (isZero_double_X (𝟙 Qv) (rel 1) 0 (by decide) (by decide)))) 1) h₀Y)
  have h₁Z : allZero (D 1) Z₂ := cone_zero ht₂ hb'
  let X := stalk 0 (V 2)
  let eX := (CategoryTheory.shiftFunctorAdd' Kb (1 : ℤ) 1 2 (by decide)).app X
  let a := eX.hom ≫ ((stalkMap 0 x)⟦(1 : ℤ)⟧')⟦(1 : ℤ)⟧'
  have ha : a ≠ 0 := by
    intro ha
    have hz : ((stalkMap 0 x)⟦(1 : ℤ)⟧')⟦(1 : ℤ)⟧' = 0 := by
      simpa [a] using congrArg (fun f => eX.inv ≫ f) ha
    have hsh : (stalkMap 0 x)⟦(1 : ℤ)⟧' = 0 := by
      apply (CategoryTheory.shiftFunctor Kb (1 : ℤ)).map_injective
      simpa using hz
    have hx : stalkMap 0 x = 0 := by
      apply (CategoryTheory.shiftFunctor Kb (1 : ℤ)).map_injective
      simpa using hsh
    exact x_ne ((stalkMap_bij 0 _ _).injective (by simpa only [stalkMap_zero] using hx))
  have hz : a ≫ k⟦(1 : ℤ)⟧' = 0 := by
    have hy : allZero (V 2) (stalk 0 (V 0)) := allZero_stalk (
      fun f => from_single_hom_ext ((isZero_single_obj_X _ _ _ _ (by decide : (2 : ℤ) ≠ 0)).eq_of_tgt
        (f.f 2) ((0 : V 2 ⟶ V 0).f 2)))
    have hj := allZero_shift (allZero_shift
      (allZero_stalk (j := 0) x_vanish) 1) 1
    let es := stalkShift (-2) 2 (V 2)
    have hcomp : (es.inv ≫ a ≫ k⟦(1 : ℤ)⟧') ≫ h⟦(1 : ℤ)⟧' = 0 := by
      rw [Category.assoc, Category.assoc, ← Functor.map_comp, hk]
      exact hj _ _
    have hi := (allBij_shift (cone_bij ht hy) 1 (-2)).injective
      (show post (stalk (-2) (V 2)) (h⟦(1 : ℤ)⟧') (es.inv ≫ a ≫ k⟦(1 : ℤ)⟧') =
        post (stalk (-2) (V 2)) (h⟦(1 : ℤ)⟧') 0 from by simpa [post] using hcomp)
    simpa [Category.assoc] using congrArg (fun f => es.hom ≫ f) hi
  obtain ⟨(b : X⟦(2 : ℤ)⟧ ⟶ Z₂), hbj⟩ := T₂.coyoneda_exact₁ ht₂ a hz
  change a = b ≫ j at hbj
  have hbne : b ≠ 0 := by
    intro hh
    exact ha (by rw [hh, zero_comp] at hbj; exact hbj)
  let L := P.trW.Q
  have hL : L.map b ≠ 0 := by
    intro hf
    apply hbne
    apply ((localTarget h₀Z h₁Z).map_bijective_of_isTriangulated L _).injective
    rw [Functor.map_zero]
    exact hf
  letI hv_iso : IsIso (L.map v) := by
    change IsIso (P.trW.Q.map T₁.mor₂)
    exact invert_second (T := T₁) ht generators_mem.1
  letI hw_iso : IsIso (L.map w) := by
    change IsIso (P.trW.Q.map T₂.mor₂)
    exact invert_second (T := T₂) ht₂ (P.le_shift 1 _ generators_mem.2)
  let vi : L.obj Z₁ ⟶ L.obj (stalk 0 (V 0)) := inv (L.map v)
  let wi : L.obj Z₂ ⟶ L.obj Z₁ := inv (L.map w)
  refine ⟨L.map b ≫ wi ≫ vi, ?_⟩
  intro hf
  apply hL
  simpa [vi, wi, Category.assoc] using congrArg (fun f => f ≫ L.map v ≫ L.map w) hf

end OMA.S_mo_45152.Proof

theorem OMA.solution : type_of% @OMA.S_mo_45152.main := by
  open OMA.S_mo_45152.Proof in
  exact ⟨D 0, D 1, V 2, V 0, witness⟩
