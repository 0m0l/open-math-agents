import OMAStatements.S_mo_509689

open OMA.S_mo_509689
open CategoryTheory CategoryTheory.Limits Opposite

namespace OMA.P_mo_509689

universe v u a b

/-! ### The two-element lattice as a category, in arbitrary universes -/

structure Two : Type b where
  val : Prop
  dummy : PUnit.{a + 1} = PUnit.{a + 1} := rfl

abbrev Two.of (p : Prop) : Two.{a, b} := ⟨p, rfl⟩

structure TwoHom (x y : Two.{a, b}) : Type a where
  le : x.val → y.val

instance (x y : Two.{a, b}) : Subsingleton (TwoHom x y) := ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩

instance : Category.{a} Two.{a, b} where
  Hom x y := TwoHom x y
  id x := ⟨fun h => h⟩
  comp f g := ⟨fun h => g.le (f.le h)⟩

instance (x y : Two.{a, b}) : Subsingleton (x ⟶ y) :=
  inferInstanceAs (Subsingleton (TwoHom x y))

def Two.homMk {x y : Two.{a, b}} (h : x.val → y.val) : x ⟶ y := TwoHom.mk h

def Two.le {x y : Two.{a, b}} (f : x ⟶ y) : x.val → y.val := TwoHom.le f

def Two.isoMk {x y : Two.{a, b}} (h : x.val ↔ y.val) : x ≅ y where
  hom := Two.homMk h.1
  inv := Two.homMk h.2
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

def predF {C : Type*} [Category* C] (p : C → Prop) (hp : ∀ X Y : C, (X ⟶ Y) → p X → p Y) :
    C ⥤ Two.{a, b} where
  obj X := Two.of (p X)
  map {X Y} f := Two.homMk (x := Two.of (p X)) (y := Two.of (p Y)) (hp X Y f)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

lemma hasColimit_two {J : Type*} [Category* J] (G : J ⥤ Two.{a, b}) : HasColimit G :=
  HasColimit.mk
    { cocone :=
        { pt := Two.of (∃ j, (G.obj j).val)
          ι :=
            { app := fun j => Two.homMk (x := G.obj j) (y := Two.of (∃ j, (G.obj j).val))
                (fun h => Exists.intro j h)
              naturality := fun _ _ _ => Subsingleton.elim _ _ } }
      isColimit :=
        { desc := fun s => Two.homMk (x := Two.of (∃ j, (G.obj j).val)) (y := s.pt)
            (fun h => h.elim fun j hj => Two.le (s.ι.app j) hj)
          fac := fun _ _ => Subsingleton.elim _ _
          uniq := fun _ _ _ => Subsingleton.elim _ _ } }

lemma preserves_two {J : Type*} [Category* J] {C : Type*} [Category* C] (G : J ⥤ C)
    (F : C ⥤ Two.{a, b}) (c : Cocone G) (hc : IsColimit c)
    (h : (F.obj c.pt).val → ∃ j : J, (F.obj (G.obj j)).val) : PreservesColimit G F :=
  preservesColimit_of_preserves_colimit_cocone hc
    { desc := fun s => Two.homMk (x := F.obj c.pt) (y := s.pt)
        (fun hx => (h hx).elim fun j hj => Two.le (s.ι.app j) hj)
      fac := fun _ _ => Subsingleton.elim _ _
      uniq := fun _ _ _ => Subsingleton.elim _ _ }

lemma exists_of_preserves_two {J : Type*} [Category* J] {C : Type*} [Category* C] (G : J ⥤ C)
    (F : C ⥤ Two.{a, b}) [PreservesColimit G F] (c : Cocone G) (hc : IsColimit c)
    (h : (F.obj c.pt).val) : ∃ j : J, (F.obj (G.obj j)).val := by
  have hc' : IsColimit (F.mapCocone c) := isColimitOfPreserves F hc
  let s : Cocone (G ⋙ F) :=
    { pt := Two.of (∃ j : J, (F.obj (G.obj j)).val)
      ι :=
        { app := fun j => Two.homMk (x := F.obj (G.obj j))
            (y := Two.of (∃ j : J, (F.obj (G.obj j)).val)) (fun hj => Exists.intro j hj)
          naturality := fun _ _ _ => Subsingleton.elim _ _ } }
  exact Two.le (hc'.desc s) h

/-! ### Valid predicates: monotone and compatible with the weighted colimits -/

def Valid (Φ : WeightClass.{v, u}) {C : Type*} [Category* C] (p : C → Prop) : Prop :=
  (∀ X Y : C, (X ⟶ Y) → p X → p Y) ∧
  ∀ (i : Φ.Index), letI := (Φ.weight i).category
    ∀ (G : (Φ.weight i).Shape ⥤ C)
      (c : Cocone (CategoryOfElements.π (Φ.weight i).functor ⋙ G)),
      IsColimit c → p c.pt →
        ∃ x : (Φ.weight i).Shape, Nonempty (Functor.obj (Φ.weight i).functor x) ∧ p (G.obj x)

lemma hasWC_two (Φ : WeightClass.{v, u}) :
    HasWeightedColimitsOfClass (C := Two.{a, b}) Φ := by
  intro i F
  letI := (Φ.weight i).category
  exact hasColimit_two _

lemma valid_preserves {Φ : WeightClass.{v, u}} {C : Type*} [Category* C]
    (hC : HasWeightedColimitsOfClass (C := C) Φ) {p : C → Prop} (hp : Valid Φ p) :
    ∀ (i : Φ.Index), letI := (Φ.weight i).category
      ∀ (G : (Φ.weight i).Shape ⥤ C),
        PreservesColimit (CategoryOfElements.π (Φ.weight i).functor ⋙ G)
          (predF.{a, b} p hp.1) := by
  intro i G
  letI := (Φ.weight i).category
  haveI : HasColimit (CategoryOfElements.π (Φ.weight i).functor ⋙ G) := hC i G
  refine preserves_two _ _ (colimit.cocone _) (colimit.isColimit _) (fun hx => ?_)
  obtain ⟨x, ⟨w⟩, hx'⟩ := hp.2 i G _ (colimit.isColimit _) hx
  exact ⟨Functor.elementsMk _ x w, hx'⟩

lemma valid_unique {Φ : WeightClass.{v, u}} {C : Type*} [Category* C] {A : Type*} [Category* A]
    {L : A ⥤ C} (hfree : IsFreeCocompletion Φ L) (p q : C → Prop) (hp : Valid Φ p)
    (hq : Valid Φ q) (h : ∀ a, p (L.obj a) ↔ q (L.obj a)) (X : C) : p X ↔ q X := by
  obtain ⟨hC, huniv⟩ := hfree
  obtain ⟨F', e, hpres, huniq⟩ := huniv (hasWC_two Φ) (L ⋙ predF p hp.1)
  obtain ⟨e1⟩ := huniq (predF p hp.1) (Iso.refl _) (valid_preserves hC hp)
  obtain ⟨e2⟩ := huniq (predF q hq.1)
    (NatIso.ofComponents (fun a => Two.isoMk (x := Two.of (q (L.obj a)))
      (y := Two.of (p (L.obj a))) (h a).symm) (fun _ => Subsingleton.elim _ _))
    (valid_preserves hC hq)
  have e3 := e1.symm ≪≫ e2
  exact ⟨fun hx => Two.le (e3.hom.app X) hx, fun hx => Two.le (e3.inv.app X) hx⟩

lemma valid_exists {Φ : WeightClass.{v, u}} {C : Type*} [Category* C] {A : Type*} [Category* A]
    {L : A ⥤ C} (hfree : IsFreeCocompletion Φ L) (T : A → Prop)
    (hT : ∀ x y : A, (x ⟶ y) → T x → T y) :
    ∃ p : C → Prop, Valid Φ p ∧ ∀ x, p (L.obj x) ↔ T x := by
  obtain ⟨hC, huniv⟩ := hfree
  obtain ⟨F', e, hpres, -⟩ := huniv (hasWC_two Φ) (predF T hT)
  refine ⟨fun X => (F'.obj X).val, ⟨fun X Y f hx => Two.le (F'.map f) hx, ?_⟩,
    fun x => ⟨fun hx => Two.le (e.hom.app x) hx, fun hx => Two.le (e.inv.app x) hx⟩⟩
  intro i G c hc hx
  letI := (Φ.weight i).category
  haveI := hpres i G
  obtain ⟨j, hj⟩ := exists_of_preserves_two _ F' c hc hx
  exact ⟨j.1, ⟨j.2⟩, hj⟩

/-! ### Sets covered by `M` -/

def Cov (M : Type*) (I : Type*) : Prop := ∃ s : M → Option I, ∀ i, ∃ m, s m = some i

def MSmall (M : Type*) {K : Type*} (E : Set K) : Prop :=
  ∃ g : M → Option K, ∀ k ∈ E, ∃ m, g m = some k

lemma MSmall.mono {M K : Type*} {E E' : Set K} (h : MSmall M E') (hE : E ⊆ E') : MSmall M E :=
  h.imp fun _ hg k hk => hg k (hE hk)

lemma msmall_empty (M : Type*) {K : Type*} : MSmall M (∅ : Set K) :=
  ⟨fun _ => none, fun _ hk => hk.elim⟩

lemma cov_of_injective {M I : Type*} (f : I → M) (hf : Function.Injective f) : Cov M I := by
  classical
  refine ⟨fun m => if h : ∃ i, f i = m then some h.choose else none, fun i => ⟨f i, ?_⟩⟩
  have h : ∃ i', f i' = f i := ⟨i, rfl⟩
  dsimp only
  rw [dif_pos h]
  exact congrArg some (hf h.choose_spec)

lemma cov_of_surjective {M I : Type*} (f : M → I) (hf : Function.Surjective f) : Cov M I :=
  ⟨fun m => some (f m), fun i => (hf i).imp fun _ hm => congrArg some hm⟩

lemma msmall_iUnion {M ι K : Type*} (hMM : Cov M (M × M)) (hι : Cov M ι) (E : ι → Set K)
    (h : ∀ x, MSmall M (E x)) : MSmall M (⋃ x, E x) := by
  choose g hg using h
  obtain ⟨s, hs⟩ := hι
  obtain ⟨t, ht⟩ := hMM
  refine ⟨fun m => (t m).bind fun mm => (s mm.1).bind fun x => g x mm.2, fun k hk => ?_⟩
  obtain ⟨x, hx⟩ := Set.mem_iUnion.1 hk
  obtain ⟨m2, hm2⟩ := hg x k hx
  obtain ⟨m1, hm1⟩ := hs x
  obtain ⟨m, hm⟩ := ht (m1, m2)
  exact ⟨m, by simp [hm, hm1, hm2]⟩

lemma msmall_union {M K : Type*} (hMM : Cov M (M × M)) (hB : Cov M Bool) {E₁ E₂ : Set K}
    (h₁ : MSmall M E₁) (h₂ : MSmall M E₂) : MSmall M (E₁ ∪ E₂) := by
  rw [Set.union_eq_iUnion]
  exact msmall_iUnion hMM hB _ (fun x => by cases x; exacts [h₂, h₁])

lemma msmall_of_cov {M I K : Type*} (hI : Cov M I) (f : I → Option K) :
    MSmall M {k | ∃ i, f i = some k} := by
  obtain ⟨s, hs⟩ := hI
  refine ⟨fun m => (s m).bind f, fun k hk => ?_⟩
  obtain ⟨i, hi⟩ := hk
  obtain ⟨m, hm⟩ := hs i
  exact ⟨m, by simp [hm, hi]⟩

lemma not_msmall_of_surj {M K : Type*} (X : Set K) (f : K → Set M)
    (hf : ∀ s, ∃ k ∈ X, f k = s) : ¬ MSmall M X := by
  rintro ⟨g, hg⟩
  refine Function.cantor_surjective (fun m => ((g m).map f).getD ∅) fun s => ?_
  obtain ⟨k, hk, rfl⟩ := hf s
  obtain ⟨m, hm⟩ := hg k hk
  exact ⟨m, by simp [hm]⟩

/-! ### Petty presheaves through generators -/

section petty

variable {A : Type u} [Category.{v} A]

lemma petty_of_gens (P : Aᵒᵖ ⥤ Type v) (I : Type v) (As : I → A)
    (x : ∀ i, P.obj (op (As i)))
    (hgen : ∀ (y : A) (z : P.obj (op y)), ∃ (i : I) (f : y ⟶ As i), P.map f.op (x i) = z) :
    IsPetty P := by
  let π : (∐ fun i => yoneda.obj (As i)) ⟶ P := Sigma.desc fun i => yonedaEquiv.symm (x i)
  haveI : ∀ X : Aᵒᵖ, Epi (π.app X) := fun X => by
    rw [epi_iff_surjective]
    intro z
    obtain ⟨i, f, hf⟩ := hgen X.unop z
    refine ⟨(Sigma.ι (fun i => yoneda.obj (As i)) i).app X f, ?_⟩
    have h1 : Sigma.ι (fun i => yoneda.obj (As i)) i ≫ π = yonedaEquiv.symm (x i) :=
      Sigma.ι_desc _ _
    have h2 := types_congr_hom (congrArg (fun m => m.app X) h1) f
    exact h2.trans hf
  haveI : Epi π := NatTrans.epi_of_epi_app π
  exact ⟨I, As, inferInstance, π, ⟨regularEpiOfEpi π⟩⟩

lemma gens_of_petty {P : Aᵒᵖ ⥤ Type v} (hP : IsPetty P) :
    ∃ (I : Type v) (As : I → A) (x : ∀ i, P.obj (op (As i))),
      ∀ (y : A) (z : P.obj (op y)), ∃ (i : I) (f : y ⟶ As i), P.map f.op (x i) = z := by
  obtain ⟨I, As, hc, π, ⟨hreg⟩⟩ := hP
  haveI : Epi π := RegularEpi.epi π hreg
  refine ⟨I, As, fun i => yonedaEquiv (Sigma.ι (fun i => yoneda.obj (As i)) i ≫ π),
    fun y z => ?_⟩
  have hsurj : Function.Surjective (π.app (op y)) := (epi_iff_surjective _).1 inferInstance
  obtain ⟨t, rfl⟩ := hsurj z
  have hcol := isColimitOfPreserves ((evaluation Aᵒᵖ (Type v)).obj (op y))
    (colimit.isColimit (Discrete.functor fun i => yoneda.obj (As i)))
  obtain ⟨⟨i⟩, f, hf⟩ := Types.jointly_surjective_of_isColimit hcol t
  refine ⟨i, f, ?_⟩
  rw [yonedaEquiv_naturality, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
  exact congrArg (fun s => π.app (op y) s) hf

/-- The equalizer of two maps is petty as soon as its elements are generated by a small family. -/
lemma eq_petty {Q P : Aᵒᵖ ⥤ Type v} (φ ψ : Q ⟶ P) (I : Type v) (As : I → A)
    (q : ∀ i, Q.obj (op (As i))) (hq : ∀ i, φ.app _ (q i) = ψ.app _ (q i))
    (hgen : ∀ (y : A) (z : Q.obj (op y)), φ.app _ z = ψ.app _ z →
      ∃ (i : I) (f : y ⟶ As i), Q.map f.op (q i) = z) :
    IsPetty (equalizer φ ψ) := by
  have hlift : ∀ (y : A) (z : Q.obj (op y)), φ.app _ z = ψ.app _ z →
      ∃ w : (equalizer φ ψ).obj (op y), (equalizer.ι φ ψ).app _ w = z := by
    intro y z hz
    have hm : yonedaEquiv.symm z ≫ φ = yonedaEquiv.symm z ≫ ψ := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hz
    refine ⟨yonedaEquiv (equalizer.lift (yonedaEquiv.symm z) hm), ?_⟩
    rw [← yonedaEquiv_comp, equalizer.lift_ι, Equiv.apply_symm_apply]
  have hinj : ∀ (y : A) (w w' : (equalizer φ ψ).obj (op y)),
      (equalizer.ι φ ψ).app _ w = (equalizer.ι φ ψ).app _ w' → w = w' := by
    intro y w w' hw
    have h1 : yonedaEquiv.symm w ≫ equalizer.ι φ ψ = yonedaEquiv.symm w' ≫ equalizer.ι φ ψ := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hw
    have h2 := (cancel_mono (equalizer.ι φ ψ)).1 h1
    simpa using congrArg yonedaEquiv h2
  choose w hw using fun i => hlift (As i) (q i) (hq i)
  refine petty_of_gens _ I As w fun y z => ?_
  have hz : φ.app _ ((equalizer.ι φ ψ).app _ z) = ψ.app _ ((equalizer.ι φ ψ).app _ z) :=
    types_congr_hom (congrArg (fun m => m.app (op y)) (equalizer.condition φ ψ)) z
  obtain ⟨i, f, hf⟩ := hgen y _ hz
  refine ⟨i, f, hinj y _ _ ?_⟩
  have hnat := types_congr_hom ((equalizer.ι φ ψ).naturality f.op) (w i)
  refine Eq.trans hnat ?_
  rw [← hf]
  exact congrArg (fun s => Q.map f.op s) (hw i)

/-- A petty presheaf into which any two parallel maps agree is lucid. -/
lemma lucid_of_subsingleton {P : Aᵒᵖ ⥤ Type v} (hP : IsPetty P)
    (hsub : ∀ (Q : Aᵒᵖ ⥤ Type v) (φ ψ : Q ⟶ P), φ = ψ) : IsLucid P := by
  refine ⟨hP, fun Q φ ψ hQ => ⟨inferInstance, ?_⟩⟩
  obtain ⟨I, As, x, hx⟩ := gens_of_petty hQ
  exact eq_petty φ ψ I As x (fun i => by rw [hsub Q φ ψ]) (fun y z _ => hx y z)

end petty

/-! ### Regime 1: `M` is small. A discrete category with too many objects. -/

lemma valid_false (Φ : WeightClass.{v, u}) {C : Type*} [Category* C] :
    Valid Φ (fun _ : C => False) :=
  ⟨fun _ _ _ h => h, fun _ _ _ _ h => h.elim⟩

structure DiscCat.{w, w'} (K : Type w') : Type w' where
  o : K
  dummy : PUnit.{w + 1} = PUnit.{w + 1} := rfl

instance (K : Type u) : Category.{v} (DiscCat.{v, u} K) where
  Hom x y := ULift.{v} (PLift (x.o = y.o))
  id _ := ⟨⟨rfl⟩⟩
  comp f g := ⟨⟨f.down.down.trans g.down.down⟩⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

lemma DiscCat.eq_of_hom {K : Type u} {x y : DiscCat.{v, u} K} (f : x ⟶ y) : x.o = y.o :=
  (ULift.down f).down

def termP (A : Type u) [Category.{v} A] : Aᵒᵖ ⥤ Type v := (Functor.const _).obj PUnit.{v + 1}

def toTermP {A : Type u} [Category.{v} A] (Q : Aᵒᵖ ⥤ Type v) : Q ⟶ termP A where
  app _ := TypeCat.ofHom (fun _ => PUnit.unit)
  naturality _ _ _ := rfl

lemma termP_sub {A : Type u} [Category.{v} A] (Q : Aᵒᵖ ⥤ Type v) (φ ψ : Q ⟶ termP A) :
    φ = ψ := by
  ext X x
  exact Subsingleton.elim (α := PUnit.{v + 1}) _ _

lemma regime1 (Φ : WeightClass.{v, u}) (M : Type u) (hMM : Cov M (M × M)) (hB : Cov M Bool)
    (hS : ∀ i : Φ.Index, Cov M (Φ.weight i).Shape) (hsm : Small.{v} M)
    (hmain : ∀ (A : Type u) [Category.{v} A],
      ∃ L : A ⥤ LucidPresheaf A, IsFreeCocompletion Φ L) : False := by
  haveI := hsm
  obtain ⟨L, hfree⟩ := hmain (DiscCat.{v, u} (Set M))
  have hpetty : IsPetty (termP (DiscCat.{v, u} (Set M))) :=
    petty_of_gens (termP (DiscCat.{v, u} (Set M))) (Shrink.{v} (Set M))
      (fun i => ⟨(equivShrink (Set M)).symm i, rfl⟩)
      (fun _ => PUnit.unit)
      (fun y z => ⟨equivShrink (Set M) y.o,
        ULift.up (PLift.up ((equivShrink (Set M)).symm_apply_apply y.o).symm),
        Subsingleton.elim (α := PUnit.{v + 1}) _ _⟩)
  let T : LucidPresheaf (DiscCat.{v, u} (Set M)) :=
    ⟨termP _, lucid_of_subsingleton hpetty termP_sub⟩
  have hex : ∀ k : Set M, ∃ p : LucidPresheaf (DiscCat.{v, u} (Set M)) → Prop,
      Valid Φ p ∧ ∀ x, p (L.obj x) ↔ x.o = k := fun k =>
    valid_exists hfree (fun x => x.o = k) (fun x y f hx => (DiscCat.eq_of_hom f).symm.trans hx)
  choose p hp hpL using hex
  have hq : Valid Φ (fun P : LucidPresheaf (DiscCat.{v, u} (Set M)) =>
      ¬ MSmall M {k | p k P}) := by
    refine ⟨fun X Y f hX hsmall => hX (hsmall.mono fun k hk => (hp k).1 X Y f hk), ?_⟩
    intro i G c hc hx
    letI := (Φ.weight i).category
    by_contra hno
    push_neg at hno
    apply hx
    refine (msmall_iUnion hMM (hS i)
      (fun x => {k | Nonempty (Functor.obj (Φ.weight i).functor x) ∧ p k (G.obj x)})
      (fun x => ?_)).mono ?_
    · by_cases hne : Nonempty (Functor.obj (Φ.weight i).functor x)
      · exact (hno x hne).mono fun k hk => hk.2
      · exact (msmall_empty M).mono fun k hk => (hne hk.1).elim
    · intro k hk
      obtain ⟨x, hx1, hx2⟩ := (hp k).2 i G c hc hk
      exact Set.mem_iUnion.2 ⟨x, hx1, hx2⟩
  obtain ⟨s, hs⟩ := hB
  obtain ⟨m₀, -⟩ := hs true
  have hall := valid_unique hfree _ _ hq (valid_false Φ)
    (fun x => ⟨fun h => h ⟨fun _ => some x.o, fun k hk => ⟨m₀, congrArg some ((hpL k x).1 hk)⟩⟩,
      False.elim⟩) T
  refine hall.1 fun hsmall => ?_
  refine not_msmall_of_surj (M := M) Set.univ id (fun s => ⟨s, trivial, rfl⟩) (hsmall.mono ?_)
  intro k _
  exact (hp k).1 _ _ (ObjectProperty.homMk (toTermP (L.obj ⟨k, rfl⟩).obj)) ((hpL k ⟨k, rfl⟩).2 rfl)

/-! ### Regime 2: `M` is not small. A category with a weakly terminal object. -/

section regime2

variable (K : Type u)

abbrev BB : Type v := ULift.{v} Bool

def PGood : Option K → Option K → (BB.{v} → BB.{v}) → Prop
  | none, none, f => f = id
  | none, some _, _ => False
  | some _, none, f => ∃ t : BB.{v}, f = fun _ => t
  | some k, some k', f => f = (fun _ => ULift.up false) ∨ (k = k' ∧ f = id)

lemma pgood_id (X : Option K) : PGood.{v, u} K X X id := by
  rcases X with _ | k
  · exact rfl
  · exact Or.inr ⟨rfl, rfl⟩

lemma pgood_comp {X Y Z : Option K} {f g : BB.{v} → BB.{v}} (hf : PGood K X Y f)
    (hg : PGood K Y Z g) : PGood K X Z (f ∘ g) := by
  rcases X with _ | k <;> rcases Y with _ | k' <;> rcases Z with _ | k''
  · have hf' : f = id := hf
    have hg' : g = id := hg
    subst hf' hg'
    exact rfl
  · exact False.elim hg
  · exact False.elim hf
  · exact False.elim hf
  · have hg' : g = id := hg
    subst hg'
    exact hf
  · exact False.elim hg
  · obtain ⟨t, rfl⟩ := hg
    exact ⟨f t, rfl⟩
  · rcases hg with rfl | ⟨rfl, rfl⟩
    · rcases hf with rfl | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
    · exact hf

structure PC.{w, w'} (K : Type w') : Type w' where
  o : Option K
  dummy : PUnit.{w + 1} = PUnit.{w + 1} := rfl

instance : Category.{v} (PC.{v, u} K) where
  Hom X Y := {f : BB.{v} → BB.{v} // PGood K X.o Y.o f}
  id X := ⟨id, pgood_id K X.o⟩
  comp f g := ⟨f.1 ∘ g.1, pgood_comp K f.2 g.2⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

abbrev pn : PC.{v, u} K := ⟨none, rfl⟩

abbrev ps (k : K) : PC.{v, u} K := ⟨some k, rfl⟩

abbrev hfn {X Y : PC.{v, u} K} (f : X ⟶ Y) : BB.{v} → BB.{v} := Subtype.val f

def eM (k : K) (t : BB.{v}) : (ps K k) ⟶ (pn K) :=
  Subtype.mk (fun _ => t) ⟨t, rfl⟩

def cM (k k' : K) : (ps K k) ⟶ (ps K k') :=
  Subtype.mk (fun _ => ULift.up false) (Or.inl rfl)

def epsM : (X : PC.{v, u} K) → (X ⟶ X)
  | ⟨none, _⟩ => 𝟙 _
  | ⟨some k, _⟩ => cM K k k

lemma hom_ind {motive : ∀ X Y : PC.{v, u} K, (X ⟶ Y) → Prop}
    (h1 : ∀ X : PC.{v, u} K, motive X X (𝟙 X))
    (h2 : ∀ k k' : K, motive (ps K k) (ps K k') (cM K k k'))
    (h3 : ∀ (k : K) (t : BB.{v}), motive (ps K k) (pn K) (eM K k t))
    {X Y : PC.{v, u} K} (f : X ⟶ Y) : motive X Y f := by
  obtain ⟨f, hf⟩ := f
  rcases X with ⟨_ | k, _⟩ <;> rcases Y with ⟨_ | k', _⟩
  · have hf' : f = id := hf
    subst hf'
    exact h1 (pn K)
  · exact False.elim hf
  · obtain ⟨t, rfl⟩ := hf
    exact h3 k t
  · rcases hf with rfl | ⟨rfl, rfl⟩
    · exact h2 k k'
    · exact h1 (ps K k)

variable {K}

/-- The colours at which some element of `P none` has equal restrictions along both edges. -/
def bad (P : (PC.{v, u} K)ᵒᵖ ⥤ Type v) : Set K :=
  {k | ∃ r : P.obj (op (pn K)),
    P.map (eM K k (ULift.up false)).op r = P.map (eM K k (ULift.up true)).op r}

def isO (P : (PC.{v, u} K)ᵒᵖ ⥤ Type v) : (X : PC.{v, u} K) → P.obj (op X) → Prop
  | ⟨none, _⟩, _ => False
  | ⟨some k, _⟩, x => ∃ r : P.obj (op (pn K)), P.map (eM K k (ULift.up true)).op r = x

def isJunk (P : (PC.{v, u} K)ᵒᵖ ⥤ Type v) : (X : PC.{v, u} K) → P.obj (op X) → Prop
  | ⟨none, _⟩, _ => False
  | ⟨some k, _⟩, x => P.map (cM K k k).op x ≠ x ∧ ¬ isO P (ps K k) x

def junk (P : (PC.{v, u} K)ᵒᵖ ⥤ Type v) : Set K :=
  {k | ∃ x : P.obj (op (ps K k)), P.map (cM K k k).op x ≠ x ∧ ¬ isO P (ps K k) x}

lemma bad_of (P : (PC.{v, u} K)ᵒᵖ ⥤ Type v) (k : K) (r : P.obj (op (pn K)))
    (x : P.obj (op (ps K k))) (h1 : P.map (eM K k (ULift.up true)).op r = x)
    (h2 : P.map (cM K k k).op x = x) : k ∈ bad P := by
  have h : (eM K k (ULift.up true)).op ≫ (cM K k k).op = (eM K k (ULift.up false)).op := rfl
  have h3 : P.map (eM K k (ULift.up false)).op r =
      P.map (cM K k k).op (P.map (eM K k (ULift.up true)).op r) := by
    rw [← h, FunctorToTypes.map_comp_apply]
  exact ⟨r, by rw [h3, h1, h2]⟩

lemma map_c_fixed (P : (PC.{v, u} K)ᵒᵖ ⥤ Type v) (k k' : K) (x : P.obj (op (ps K k'))) :
    P.map (cM K k k).op (P.map (cM K k k').op x) = P.map (cM K k k').op x := by
  have h : (cM K k k').op ≫ (cM K k k).op = (cM K k k').op := rfl
  rw [← FunctorToTypes.map_comp_apply, h]

lemma map_e_fixed (P : (PC.{v, u} K)ᵒᵖ ⥤ Type v) (k : K) (r : P.obj (op (pn K))) :
    P.map (cM K k k).op (P.map (eM K k (ULift.up false)).op r) =
      P.map (eM K k (ULift.up false)).op r := by
  have h : (eM K k (ULift.up false)).op ≫ (cM K k k).op = (eM K k (ULift.up false)).op :=
    rfl
  rw [← FunctorToTypes.map_comp_apply, h]

lemma bad_mono {P P' : (PC.{v, u} K)ᵒᵖ ⥤ Type v} (g : P ⟶ P') : bad P ⊆ bad P' := by
  rintro k ⟨r, hr⟩
  refine ⟨g.app _ r, ?_⟩
  have n1 := types_congr_hom (g.naturality (eM K k (ULift.up false)).op) r
  have n2 := types_congr_hom (g.naturality (eM K k (ULift.up true)).op) r
  exact n1.symm.trans ((congrArg (fun s => g.app _ s) hr).trans n2)

lemma junk_small {M : Type*} (hI : ∀ I : Type v, Cov M I) {P : (PC.{v, u} K)ᵒᵖ ⥤ Type v}
    (hP : IsPetty P) : MSmall M (junk P) := by
  obtain ⟨I, As, x, hx⟩ := gens_of_petty hP
  refine (msmall_of_cov (hI I) (fun i => (As i).o)).mono ?_
  rintro k ⟨z, hz⟩
  obtain ⟨i, f, hf⟩ := hx (ps K k) z
  have key : ∀ {X Y : PC.{v, u} K} (f : X ⟶ Y) (w : P.obj (op Y)), isJunk P X (P.map f.op w) → X = Y := by
    intro X Y f
    refine hom_ind K (motive := fun X Y f => ∀ w : P.obj (op Y),
      isJunk P X (P.map f.op w) → X = Y) ?_ ?_ ?_ f
    · intro X w _
      rfl
    · intro k k' w hw
      obtain ⟨hw1, -⟩ := hw
      exact (hw1 (map_c_fixed P k k' w)).elim
    · intro k t w hw
      obtain ⟨hw1, hw2⟩ := hw
      obtain ⟨_ | _⟩ := t
      · exact (hw1 (map_e_fixed P k w)).elim
      · exact (hw2 (Exists.intro w rfl)).elim
  exact ⟨i, (congrArg PC.o (key f (x i) (by rw [hf]; exact hz))).symm⟩

/-! The test presheaves `ZP E`: the quotient of the representable at `none` collapsing the two
edges at the colours in `E`. -/

noncomputable def nrm (E : Set K) : Option K → BB.{v} → BB.{v}
  | none, _ => ULift.up false
  | some k, t => @ite _ (k ∈ E) (Classical.propDecidable _) (ULift.up false) t

lemma nrm_in (E : Set K) {k : K} (h : k ∈ E) (t : BB.{v}) : nrm E (some k) t = ULift.up false :=
  if_pos h

lemma nrm_out (E : Set K) {k : K} (h : k ∉ E) (t : BB.{v}) : nrm E (some k) t = t :=
  if_neg h

lemma nrm_idem (E : Set K) (X : Option K) (t : BB.{v}) : nrm E X (nrm E X t) = nrm E X t := by
  rcases X with _ | k
  · rfl
  · by_cases h : k ∈ E
    · rw [nrm_in E h, nrm_in E h]
    · rw [nrm_out E h]

lemma nrm_hom (E : Set K) {X Y : PC.{v, u} K} (f : X ⟶ Y) (t : BB.{v}) :
    nrm E X.o (hfn K f (nrm E Y.o t)) = nrm E X.o (hfn K f t) := by
  revert t
  refine hom_ind K (motive := fun X Y f => ∀ t : BB.{v},
    nrm E X.o (hfn K f (nrm E Y.o t)) = nrm E X.o (hfn K f t)) ?_ ?_ ?_ f
  · intro X t
    exact nrm_idem E X.o t
  · intro k k' t
    rfl
  · intro k t' t
    rfl

noncomputable def ZP (E : Set K) : (PC.{v, u} K)ᵒᵖ ⥤ Type v where
  obj X := {t : BB.{v} // nrm E X.unop.o t = t}
  map {X Y} f := TypeCat.ofHom (fun z => ⟨nrm E Y.unop.o (hfn K f.unop z.1), nrm_idem E _ _⟩)
  map_id X := by
    ext z
    exact congrArg ULift.down z.2
  map_comp f g := by
    ext z
    exact congrArg ULift.down (nrm_hom E g.unop (hfn K f.unop z.1)).symm

lemma bad_ZP_subset (E : Set K) : bad (ZP E : (PC.{v, u} K)ᵒᵖ ⥤ Type v) ⊆ E := by
  rintro k ⟨r, hr⟩
  by_contra hk
  have h2 : nrm E (some k) (ULift.up false : BB.{v}) = nrm E (some k) (ULift.up true) :=
    congrArg Subtype.val hr
  rw [nrm_out E hk, nrm_out E hk] at h2
  exact Bool.noConfusion (congrArg ULift.down h2)

lemma subset_bad_ZP (E : Set K) : E ⊆ bad (ZP E : (PC.{v, u} K)ᵒᵖ ⥤ Type v) := by
  intro k hk
  refine ⟨⟨ULift.up false, rfl⟩, Subtype.ext ?_⟩
  show nrm E (some k) (ULift.up false : BB.{v}) = nrm E (some k) (ULift.up true)
  rw [nrm_in E hk, nrm_in E hk]

lemma ZP_petty (E : Set K) : IsPetty (ZP E : (PC.{v, u} K)ᵒᵖ ⥤ Type v) := by
  refine petty_of_gens (ZP E) PUnit.{v + 1} (fun _ => pn K)
    (fun _ => ⟨ULift.up false, rfl⟩) (fun y z => ?_)
  rcases y with ⟨_ | k, _⟩
  · exact ⟨PUnit.unit, 𝟙 (pn K), Subtype.ext z.2⟩
  · exact ⟨PUnit.unit, eM K k z.1, Subtype.ext z.2⟩

lemma ZP_eps_const (E : Set K) (X : PC.{v, u} K) (z z' : (ZP E).obj (op X)) :
    (ZP E).map (epsM K X).op z = (ZP E).map (epsM K X).op z' := by
  rcases X with ⟨_ | k, _⟩ <;> exact Subtype.ext rfl

lemma ZP_lucid (E : Set K) : IsLucid (ZP E : (PC.{v, u} K)ᵒᵖ ⥤ Type v) := by
  refine ⟨ZP_petty E, fun Q φ ψ hQ => ⟨inferInstance, ?_⟩⟩
  obtain ⟨I, As, x, hx⟩ := gens_of_petty hQ
  have key : ∀ {X Y : PC.{v, u} K} (f : X ⟶ Y) (w : Q.obj (op Y)), φ.app _ w ≠ ψ.app _ w →
      φ.app _ (Q.map f.op w) = ψ.app _ (Q.map f.op w) →
      Q.map f.op (Q.map (epsM K Y).op w) = Q.map f.op w := by
    intro X Y f
    refine hom_ind K (motive := fun X Y f => ∀ w : Q.obj (op Y), φ.app _ w ≠ ψ.app _ w →
      φ.app _ (Q.map f.op w) = ψ.app _ (Q.map f.op w) →
      Q.map f.op (Q.map (epsM K Y).op w) = Q.map f.op w) ?_ ?_ ?_ f
    · intro X w hne heq
      exact absurd (by simpa using heq) hne
    · intro k k' w _ _
      have h : (cM K k' k').op ≫ (cM K k k').op = (cM K k k').op := rfl
      show Q.map (cM K k k').op (Q.map (cM K k' k').op w) = Q.map (cM K k k').op w
      rw [← FunctorToTypes.map_comp_apply, h]
    · intro k t w hne _
      exact absurd (Subtype.ext ((φ.app _ w).2.symm.trans (ψ.app _ w).2)) hne
  refine eq_petty φ ψ ({i : I // φ.app _ (x i) = ψ.app _ (x i)} ⊕ I)
    (Sum.elim (fun i => As i.1) As)
    (fun i' => match i' with
      | Sum.inl i => x i.1
      | Sum.inr i => Q.map (epsM K (As i)).op (x i)) ?_ ?_
  · rintro (i | i)
    · exact i.2
    · have n1 := types_congr_hom (φ.naturality (epsM K (As i)).op) (x i)
      have n2 := types_congr_hom (ψ.naturality (epsM K (As i)).op) (x i)
      exact n1.trans ((ZP_eps_const E (As i) _ _).trans n2.symm)
  · intro y z hz
    obtain ⟨i, f, rfl⟩ := hx y z
    by_cases hi : φ.app _ (x i) = ψ.app _ (x i)
    · exact ⟨Sum.inl ⟨i, hi⟩, f, rfl⟩
    · exact ⟨Sum.inr i, f, key f (x i) hi hz⟩

/-! The canonical map to `ZP E` from a presheaf whose bad colours lie in `E`. -/

noncomputable def tauFn (P : (PC.{v, u} K)ᵒᵖ ⥤ Type v) (X : PC.{v, u} K) (x : P.obj (op X)) :
    BB.{v} :=
  @ite _ (isO P X x) (Classical.propDecidable _) (ULift.up true) (ULift.up false)

lemma tau_pos (P : (PC.{v, u} K)ᵒᵖ ⥤ Type v) {X : PC K} {x : P.obj (op X)}
    (h : isO P X x) : tauFn P X x = ULift.up true := if_pos h

lemma tau_neg (P : (PC.{v, u} K)ᵒᵖ ⥤ Type v) {X : PC K} {x : P.obj (op X)}
    (h : ¬ isO P X x) : tauFn P X x = ULift.up false := if_neg h

lemma tau_nat (P : (PC.{v, u} K)ᵒᵖ ⥤ Type v) (E : Set K) (hbad : bad P ⊆ E) {X Y : PC.{v, u} K} (f : X ⟶ Y)
    (x : P.obj (op Y)) :
    nrm E X.o (tauFn P X (P.map f.op x)) =
      nrm E X.o (hfn K f (nrm E Y.o (tauFn P Y x))) := by
  rw [nrm_hom]
  revert x
  refine hom_ind K (motive := fun X Y f => ∀ x : P.obj (op Y),
    nrm E X.o (tauFn P X (P.map f.op x)) = nrm E X.o (hfn K f (tauFn P Y x))) ?_ ?_ ?_ f
  · intro X x
    have h : P.map (𝟙 X).op x = x := by simp
    rw [h]
    rfl
  · intro k k' x
    by_cases hk : k ∈ E
    · rw [nrm_in E hk, nrm_in E hk]
    · have hno : ¬ isO P (ps K k) (P.map (cM K k k').op x) := by
        rintro ⟨r, hr⟩
        exact hk (hbad (bad_of P k r _ hr (map_c_fixed P k k' x)))
      rw [tau_neg P hno]
      rfl
  · intro k t r
    by_cases hk : k ∈ E
    · rw [nrm_in E hk, nrm_in E hk]
    · obtain ⟨_ | _⟩ := t
      · have hno : ¬ isO P (ps K k) (P.map (eM K k (ULift.up false)).op r) := by
          rintro ⟨r', hr'⟩
          exact hk (hbad (bad_of P k r' _ hr' (map_e_fixed P k r)))
        rw [tau_neg P hno]
        rfl
      · have hyes : isO P (ps K k) (P.map (eM K k (ULift.up true)).op r) :=
          Exists.intro r rfl
        rw [tau_pos P hyes]
        rfl

noncomputable def tauHom (P : (PC.{v, u} K)ᵒᵖ ⥤ Type v) (E : Set K) (hbad : bad P ⊆ E) :
    P ⟶ ZP E where
  app X := TypeCat.ofHom (fun x => ⟨nrm E X.unop.o (tauFn P X.unop x), nrm_idem E _ _⟩)
  naturality X Y f :=
    ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (tau_nat P E hbad f.unop x)

lemma tau_compat {P P' : (PC.{v, u} K)ᵒᵖ ⥤ Type v} (g : P ⟶ P') (E : Set K) (hP : bad P ⊆ E)
    (hP' : bad P' ⊆ E) (hjunk : junk P ⊆ E) : g ≫ tauHom P' E hP' = tauHom P E hP := by
  refine NatTrans.ext (funext fun X => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_)
  show nrm E X.unop.o (tauFn P' X.unop (g.app X x)) = nrm E X.unop.o (tauFn P X.unop x)
  rcases X with ⟨⟨_ | k, _⟩⟩
  · rfl
  · show nrm E (some k) (tauFn P' (ps K k) (g.app (op (ps K k)) x)) =
      nrm E (some k) (tauFn P (ps K k) x)
    by_cases hk : k ∈ E
    · rw [nrm_in E hk, nrm_in E hk]
    · by_cases hO : isO P (ps K k) x
      · have hO2 := hO
        obtain ⟨r, hr⟩ := hO2
        have hO' : isO P' (ps K k) (g.app _ x) := by
          refine Exists.intro (g.app _ r) ?_
          have n := types_congr_hom (g.naturality (eM K k (ULift.up true)).op) r
          exact n.symm.trans (congrArg (fun s => g.app _ s) hr)
        rw [tau_pos P' hO', tau_pos P hO]
      · have hfix : P.map (cM K k k).op x = x := by
          by_contra hne
          exact hk (hjunk ⟨x, hne, hO⟩)
        have hO' : ¬ isO P' (ps K k) (g.app _ x) := by
          rintro ⟨r', hr'⟩
          have n := types_congr_hom (g.naturality (cM K k k).op) x
          have hfix' : P'.map (cM K k k).op (g.app _ x) = g.app _ x :=
            n.symm.trans (congrArg (fun s => g.app _ s) hfix)
          exact hk (hP' (bad_of P' k r' _ hr' hfix'))
        rw [tau_neg P' hO', tau_neg P hO]

lemma valid_bad (Φ : WeightClass.{v, u}) (M : Type u) (hMM : Cov M (M × M)) (hB : Cov M Bool)
    (hS : ∀ i : Φ.Index, Cov M (Φ.weight i).Shape) (hI : ∀ I : Type v, Cov M I) (X : Set K) :
    Valid Φ (fun P : LucidPresheaf (PC.{v, u} K) => ¬ MSmall M (bad P.obj ∩ X)) := by
  refine ⟨fun P P' f hP hsmall =>
    hP (hsmall.mono (Set.inter_subset_inter_left _ (bad_mono f.hom))), ?_⟩
  intro i G c hc hx
  letI := (Φ.weight i).category
  by_contra hno
  push_neg at hno
  apply hx
  let E : Set K := ⋃ x : (Φ.weight i).Shape,
    {k | Nonempty (Functor.obj (Φ.weight i).functor x) ∧
      (k ∈ bad (G.obj x).obj ∨ k ∈ junk (G.obj x).obj)}
  have hbadE : ∀ j : (Φ.weight i).functor.Elements, bad (G.obj j.1).obj ⊆ E :=
    fun j k hk => Set.mem_iUnion.2 ⟨j.1, ⟨j.2⟩, Or.inl hk⟩
  have hjunkE : ∀ j : (Φ.weight i).functor.Elements, junk (G.obj j.1).obj ⊆ E :=
    fun j k hk => Set.mem_iUnion.2 ⟨j.1, ⟨j.2⟩, Or.inr hk⟩
  let s : Cocone (CategoryOfElements.π (Φ.weight i).functor ⋙ G) :=
    { pt := ⟨ZP E, ZP_lucid E⟩
      ι :=
        { app := fun j => ObjectProperty.homMk (tauHom (G.obj j.1).obj E (hbadE j))
          naturality := fun j j' f => by
            refine (ObjectProperty.hom_ext _ ?_).trans (Category.comp_id _).symm
            exact tau_compat (G.map f.val).hom E (hbadE j) (hbadE j') (hjunkE j) } }
  have hd : bad c.pt.obj ⊆ E := (bad_mono (hc.desc s).hom).trans (bad_ZP_subset E)
  refine (msmall_iUnion hMM (hS i)
    (fun x => {k | Nonempty (Functor.obj (Φ.weight i).functor x) ∧
      (k ∈ bad (G.obj x).obj ∩ X ∨ k ∈ junk (G.obj x).obj)}) (fun x => ?_)).mono ?_
  · by_cases hne : Nonempty (Functor.obj (Φ.weight i).functor x)
    · exact (msmall_union hMM hB (hno x hne)
        (junk_small hI (G.obj x).property.1)).mono fun k hk => hk.2
    · exact (msmall_empty M).mono fun k hk => (hne hk.1).elim
  · rintro k ⟨hk1, hk2⟩
    obtain ⟨x, hne, h | h⟩ := Set.mem_iUnion.1 (hd hk1)
    · exact Set.mem_iUnion.2 ⟨x, hne, Or.inl ⟨h, hk2⟩⟩
    · exact Set.mem_iUnion.2 ⟨x, hne, Or.inr h⟩

end regime2

lemma regime2 (Φ : WeightClass.{v, u}) (M : Type u) (hMM : Cov M (M × M)) (hB : Cov M Bool)
    (hS : ∀ i : Φ.Index, Cov M (Φ.weight i).Shape) (hI : ∀ I : Type v, Cov M I)
    (hmain : ∀ (A : Type u) [Category.{v} A],
      ∃ L : A ⥤ LucidPresheaf A, IsFreeCocompletion Φ L) : False := by
  obtain ⟨L, hfree⟩ := hmain (PC.{v, u} (Set M ⊕ Set M))
  have hval := fun X : Set (Set M ⊕ Set M) => valid_bad Φ M hMM hB hS hI X
  let k₀ : Set M ⊕ Set M := Sum.inl ∅
  let q : Set (Set M ⊕ Set M) → LucidPresheaf (PC.{v, u} (Set M ⊕ Set M)) → Prop :=
    fun X P => ¬ MSmall M (bad P.obj ∩ X)
  have hsome : ∀ (X : Set (Set M ⊕ Set M)) (k : Set M ⊕ Set M),
      q X (L.obj (ps _ k)) ↔ q X (L.obj (ps _ k₀)) := fun X k =>
    ⟨(hval X).1 _ _ (L.map (cM _ k k₀)), (hval X).1 _ _ (L.map (cM _ k₀ k))⟩
  have hba : ∀ X : Set (Set M ⊕ Set M), q X (L.obj (ps _ k₀)) → q X (L.obj (pn _)) := fun X =>
    (hval X).1 _ _ (L.map (eM _ k₀ (ULift.up false)))
  have key : ∀ X Y : Set (Set M ⊕ Set M), (q X (L.obj (pn _)) ↔ q Y (L.obj (pn _))) →
      (q X (L.obj (ps _ k₀)) ↔ q Y (L.obj (ps _ k₀))) →
      ∀ E : Set (Set M ⊕ Set M), (¬ MSmall M (E ∩ X)) ↔ (¬ MSmall M (E ∩ Y)) := by
    intro X Y ha hb E
    have h1 := valid_unique hfree (q X) (q Y) (hval X) (hval Y)
      (fun x => by
        rcases x with ⟨_ | k, _⟩
        · exact ha
        · exact (hsome X k).trans (hb.trans (hsome Y k).symm))
      ⟨ZP E, ZP_lucid E⟩
    have h2 : (¬ MSmall M (bad (ZP E : (PC.{v, u} (Set M ⊕ Set M))ᵒᵖ ⥤ Type v) ∩ X)) ↔
        (¬ MSmall M (bad (ZP E : (PC.{v, u} (Set M ⊕ Set M))ᵒᵖ ⥤ Type v) ∩ Y)) := h1
    have hE : bad (ZP E : (PC.{v, u} (Set M ⊕ Set M))ᵒᵖ ⥤ Type v) = E :=
      Set.Subset.antisymm (bad_ZP_subset E) (subset_bad_ZP E)
    rw [hE] at h2
    exact h2
  have sep : ∀ X Y E : Set (Set M ⊕ Set M), MSmall M (E ∩ X) → ¬ MSmall M (E ∩ Y) →
      ¬ ((q X (L.obj (pn _)) ↔ q Y (L.obj (pn _))) ∧
        (q X (L.obj (ps _ k₀)) ↔ q Y (L.obj (ps _ k₀)))) :=
    fun X Y E h1 h2 hD => (key X Y hD.1 hD.2 E).2 h2 h1
  let X₁ : Set (Set M ⊕ Set M) := Set.range Sum.inl
  let X₂ : Set (Set M ⊕ Set M) := Set.range Sum.inr
  have n1 : ¬ MSmall M X₁ :=
    not_msmall_of_surj X₁ (Sum.elim id (fun _ => ∅)) (fun s => ⟨Sum.inl s, ⟨s, rfl⟩, rfl⟩)
  have n2 : ¬ MSmall M X₂ :=
    not_msmall_of_surj X₂ (Sum.elim (fun _ => ∅) id) (fun s => ⟨Sum.inr s, ⟨s, rfl⟩, rfl⟩)
  have nU : ¬ MSmall M (Set.univ : Set (Set M ⊕ Set M)) := fun h =>
    n1 (h.mono (Set.subset_univ _))
  have e12 : MSmall M (X₁ ∩ X₂) := (msmall_empty M).mono (by
    rintro k ⟨⟨s, rfl⟩, ⟨s', hs'⟩⟩
    exact (Sum.inr_ne_inl hs').elim)
  have e21 : MSmall M (X₂ ∩ X₁) := e12.mono (fun k hk => ⟨hk.2, hk.1⟩)
  have em : ∀ E : Set (Set M ⊕ Set M), MSmall M (E ∩ ∅) := fun E =>
    (msmall_empty M).mono Set.inter_subset_right
  have a0 : ¬ q ∅ (L.obj (pn _)) := fun h => h (em _)
  have b0 : ¬ q ∅ (L.obj (ps _ k₀)) := fun h => h (em _)
  have pos : ∀ X : Set (Set M ⊕ Set M), ¬ MSmall M (X ∩ X) → q X (L.obj (pn _)) := by
    intro X hX
    by_cases h : q X (L.obj (pn _))
    · exact h
    · exact (sep ∅ X X (em X) hX
        ⟨⟨fun h' => (a0 h').elim, fun h' => (h h').elim⟩,
          ⟨fun h' => (b0 h').elim, fun h' => (h (hba X h')).elim⟩⟩).elim
  have a1 : q X₁ (L.obj (pn _)) := pos X₁ (by rw [Set.inter_self]; exact n1)
  have a2 : q X₂ (L.obj (pn _)) := pos X₂ (by rw [Set.inter_self]; exact n2)
  have aU : q Set.univ (L.obj (pn _)) := pos Set.univ (by rw [Set.inter_self]; exact nU)
  have d12 := sep X₁ X₂ X₂ e21 (by rw [Set.inter_self]; exact n2)
  have d1U := sep X₁ Set.univ X₂ e21 (by rw [Set.inter_univ]; exact n2)
  have d2U := sep X₂ Set.univ X₁ e12 (by rw [Set.inter_univ]; exact n1)
  by_cases h1 : q X₁ (L.obj (ps _ k₀)) <;> by_cases h2 : q X₂ (L.obj (ps _ k₀)) <;>
    by_cases h3 : q Set.univ (L.obj (ps _ k₀)) <;>
    first
    | exact d12 ⟨iff_of_true a1 a2, iff_of_true h1 h2⟩
    | exact d12 ⟨iff_of_true a1 a2, iff_of_false h1 h2⟩
    | exact d1U ⟨iff_of_true a1 aU, iff_of_true h1 h3⟩
    | exact d1U ⟨iff_of_true a1 aU, iff_of_false h1 h3⟩
    | exact d2U ⟨iff_of_true a2 aU, iff_of_true h2 h3⟩
    | exact d2U ⟨iff_of_true a2 aU, iff_of_false h2 h3⟩

lemma final (Φ : WeightClass.{v, u})
    (hmain : ∀ (A : Type u) [Category.{v} A],
      ∃ L : A ⥤ LucidPresheaf A, IsFreeCocompletion Φ L) : False := by
  let M : Type u := ℕ → (Bool ⊕ (Σ i : Φ.Index, (Φ.weight i).Shape))
  have hMM : Cov M (M × M) :=
    cov_of_surjective _
      ((Equiv.arrowCongr Equiv.natSumNatEquivNat.symm (Equiv.refl _)).trans
        (Equiv.sumArrowEquivProdArrow ℕ ℕ _)).surjective
  have hB : Cov M Bool :=
    cov_of_surjective (fun m : M => Sum.elim id (fun _ => false) (m 0))
      (fun t => ⟨fun _ => Sum.inl t, rfl⟩)
  have hS : ∀ i : Φ.Index, Cov M (Φ.weight i).Shape := fun i =>
    cov_of_injective (fun x _ => Sum.inr ⟨i, x⟩) (fun x y h => by
      have h0 := congrFun h 0
      simpa using h0)
  by_cases hsm : Small.{v} M
  · exact regime1 Φ M hMM hB hS hsm hmain
  · refine regime2 Φ M hMM hB hS (fun I => ?_) hmain
    rcases Function.Embedding.total I M with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact cov_of_injective e e.injective
    · exact (hsm (small_of_injective e.injective)).elim

end OMA.P_mo_509689

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509689.main) := by
  rintro ⟨Φ, hmain⟩
  exact OMA.P_mo_509689.final Φ hmain
