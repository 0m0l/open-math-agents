import OMAStatements.S_mo_127218
open CategoryTheory Opposite AlgebraicGeometry Topology TopologicalSpace
open OMA.S_mo_127218
noncomputable section
namespace Helper

variable {X Y Z : LocallyRingedSpace.{0}}
abbrev St (X : LocallyRingedSpace.{0}) (x : X) := X.presheaf.stalk x
abbrev Sec (X : LocallyRingedSpace.{0}) (U : Opens X) := X.presheaf.obj (op U)

lemma sg (f : X ⟶ Y) (U : Opens Y) (x : X) (h : f.base x ∈ U) (s : Sec Y U) :
    f.stalkMap x (Y.presheaf.germ U (f.base x) h s) =
      X.presheaf.germ ((Opens.map f.base).obj U) x h (f.c.app (op U) s) :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (LocallyRingedSpace.stalkMap_germ f U x h)) s

lemma glue (V : Opens X) (b : ∀ x : X, x ∈ V → St X x)
    (hl : ∀ x : V, ∃ (W : Opens X) (_ : x.val ∈ W) (l : W ≤ V) (s : Sec X W),
      ∀ (y : X) (h : y ∈ W), X.presheaf.germ W y h s = b y (l h)) :
    ∃ a : Sec X V, ∀ (x : X) (h : x ∈ V), X.presheaf.germ V x h a = b x h := by
  choose W hw l s hs using hl
  have he : iSup W = V := le_antisymm (iSup_le l) fun x hx =>
    Opens.mem_iSup.mpr ⟨⟨x,hx⟩,hw ⟨x,hx⟩⟩
  have hc : X.presheaf.IsCompatible W s := by
    intro i j
    apply TopCat.Presheaf.section_ext X.sheaf
    intro x h
    erw [TopCat.Presheaf.germ_res_apply,TopCat.Presheaf.germ_res_apply,hs,hs]
  obtain ⟨a,ha,_⟩ := X.sheaf.existsUnique_gluing W s hc
  refine ⟨X.presheaf.map (homOfLE he.ge).op a,fun x h => ?_⟩
  erw [TopCat.Presheaf.germ_res_apply]
  let i : V := ⟨x,h⟩
  exact (X.presheaf.germ_res_apply (homOfLE (le_iSup W i)) x (hw i) a).symm.trans
    ((congrArg (X.presheaf.germ (W i) x (hw i)) (ha i)).trans (hs i x (hw i)))

lemma extS {U : Opens X} {s t : Sec X U} (e : ∀ (x : X) (h : x ∈ U),
    X.presheaf.germ U x h s = X.presheaf.germ U x h t) : s = t :=
  TopCat.Presheaf.section_ext X.sheaf U s t e

lemma extHom {f g : X ⟶ Y} (e : f.base = g.base)
    (h : ∀ x : X, HEq (f.stalkMap x).hom (g.stalkMap x).hom) : f = g := by
  rcases f with ⟨⟨p,c⟩,l⟩
  rcases g with ⟨⟨r,d⟩,m⟩
  change p = r at e
  subst r
  refine LocallyRingedSpace.Hom.ext rfl ?_
  apply heq_of_eq
  ext U a
  apply extS
  intro x hx
  have H := eq_of_heq (h x)
  exact (sg (X := X) (Y := Y) ⟨⟨p,c⟩,l⟩ U x hx a).symm.trans
    ((DFunLike.congr_fun H _).trans (sg (X := X) (Y := Y) ⟨⟨p,d⟩,m⟩ U x hx a))

lemma makeHom (p : X.toTopCat ⟶ Y.toTopCat) (q : ∀ x : X, St Y (p x) →+* St X x)
    (hl : ∀ x, IsLocalHom (q x))
    (hg : ∀ (U : Opens Y) (a : Sec Y U), ∃ b : Sec X ((Opens.map p).obj U),
      ∀ (x : X) (h : x ∈ (Opens.map p).obj U), X.presheaf.germ ((Opens.map p).obj U) x h b =
        q x (Y.presheaf.germ U (p x) h a)) :
    ∃ f : X ⟶ Y, ∃ _e : f.base = p, ∀ x : X, HEq (f.stalkMap x).hom (q x) := by
  choose b hb using hg
  let c (U : Opens Y) : Sec Y U →+* Sec X ((Opens.map p).obj U) := {
    toFun := b U
    map_zero' := by apply extS; intro x h; erw [hb,map_zero,map_zero,map_zero]
    map_one' := by apply extS; intro x h; erw [hb,map_one,map_one,map_one]
    map_add' := by intro a d; apply extS; intro x h; dsimp; erw [hb,map_add,map_add,map_add,hb,hb]
    map_mul' := by intro a d; apply extS; intro x h; dsimp; erw [hb,map_mul,map_mul,map_mul,hb,hb] }
  let f : X.toPresheafedSpace ⟶ Y.toPresheafedSpace := {
    base := p
    c := {
      app := fun U => CommRingCat.ofHom (c U.unop)
      naturality := by
        intro U V i
        ext a
        apply extS
        intro x h
        change X.presheaf.germ _ x h (b V.unop (Y.presheaf.map i a)) =
          X.presheaf.germ _ x h (X.presheaf.map ((Opens.map p).map i.unop).op (b U.unop a))
        erw [hb]
        erw [TopCat.Presheaf.germ_res_apply,TopCat.Presheaf.germ_res_apply,hb] } }
  have eq (x : X) : (f.stalkMap x).hom = q x := by
    ext a
    obtain ⟨U,h,s,rfl⟩ := Y.presheaf.exists_germ_eq (x := p x) a
    exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (PresheafedSpace.stalkMap_germ f U x h)) s).trans (hb U s x h)
  exact ⟨⟨f,fun x => (eq x).symm ▸ hl x⟩,rfl,fun x => heq_of_eq (eq x)⟩

def K (i : Y ⟶ Z) (z : Z) : Ideal (St Z z) :=
  Ideal.span {a | ∃ (U : Opens Z) (h : z ∈ U) (s : Sec Z U),
    i.c.app (op U) s = 0 ∧ Z.presheaf.germ U z h s = a}

lemma kmem (i : Y ⟶ Z) (U : Opens Z) (z : Z) (h : z ∈ U) (s : Sec Z U)
    (e : i.c.app (op U) s = 0) : Z.presheaf.germ U z h s ∈ K i z :=
  Ideal.subset_span ⟨U,h,s,e,rfl⟩

lemma kle (i : Y ⟶ Z) (y : Y) : K i (i.base y) ≤ RingHom.ker (i.stalkMap y).hom := by
  apply Ideal.span_le.mpr
  rintro a ⟨U,h,s,e,rfl⟩
  exact (sg i U y h s).trans (by rw [e,map_zero])

lemma keq (i : Y ⟶ Z) (hi : IsEmbedding i.base) (y : Y) :
    K i (i.base y) = RingHom.ker (i.stalkMap y).hom := by
  refine le_antisymm (kle i y) ?_
  intro a ha
  obtain ⟨U,h,s,rfl⟩ := Z.presheaf.exists_germ_eq (x := i.base y) a
  have e := (sg i U y h s).symm.trans (show i.stalkMap y _ = 0 from ha)
  obtain ⟨W,hw,r,t,et⟩ := Y.presheaf.germ_eq y h h (i.c.app (op U) s)
    (0 : Sec Y ((Opens.map i.base).obj U)) (e.trans (map_zero _).symm)
  obtain ⟨V,hV,eV⟩ := hi.isInducing.isOpen_iff.mp W.isOpen
  let L : Opens Z := U ⊓ ⟨V,hV⟩
  let j : L ⟶ U := homOfLE inf_le_left
  have hy : i.base y ∈ L := ⟨h,show y ∈ i.base ⁻¹' V by rw [eV]; exact hw⟩
  rw [← Z.presheaf.germ_res_apply j (i.base y) hy s]
  apply kmem
  apply extS
  intro x hx
  have hxw : x ∈ W := by rw [← SetLike.mem_coe,← eV]; exact hx.2
  erw [← sg,TopCat.Presheaf.germ_res_apply,sg]
  exact (Y.presheaf.germ_res_apply r x hxw _).symm.trans
    ((congrArg (Y.presheaf.germ W x hxw) et).trans (by rw [map_zero,map_zero,map_zero]))

lemma factor (i : Y ⟶ Z) (hi : IsEmbedding i.base)
    (hs : ∀ y, Function.Surjective (i.stalkMap y)) (f : X ⟶ Z)
    (hr : ∀ x : X, f.base x ∈ Set.range i.base)
    (hk : ∀ x : X, K i (f.base x) ≤ RingHom.ker (f.stalkMap x).hom) :
    ∃ u : X ⟶ Y, u ≫ i = f := by
  choose r er using hr
  let p : X.toTopCat ⟶ Y.toTopCat := TopCat.ofHom ⟨r,
    hi.isInducing.continuous_iff.mpr (by rw [show i.base ∘ r = f.base from funext er]; exact f.base.hom.continuous)⟩
  have aux (x : X) (z : Z) (e : i.base (p x) = z) (m : St Z z →+* St X x)
      (hm : IsLocalHom m) (h : K i z ≤ RingHom.ker m) :
      ∃ q : St Y (p x) →+* St X x, IsLocalHom q ∧
        HEq (q.comp (i.stalkMap (p x)).hom) m ∧
        ∀ (U : Opens Z) (l : i.base (p x) ∈ U) (l' : z ∈ U) (a : Sec Z U),
          q (i.stalkMap (p x) (Z.presheaf.germ U _ l a)) = m (Z.presheaf.germ U _ l' a) := by
    subst z
    rw [keq i hi] at h
    let q := RingHom.liftOfSurjective (i.stalkMap (p x)).hom (hs _) ⟨m,h⟩
    have eq (a) : q (i.stalkMap (p x) a) = m a :=
      RingHom.liftOfSurjective_comp_apply _ (hs _) ⟨m,h⟩ a
    refine ⟨q,⟨?_⟩,heq_of_eq (RingHom.ext eq),fun U l l' a => eq _⟩
    intro b hb
    obtain ⟨a,rfl⟩ := hs (p x) b
    rw [eq] at hb
    exact (isUnit_of_map_unit m _ hb).map (i.stalkMap (p x)).hom
  choose q hq eq hg using fun x => aux x _ (er x) (f.stalkMap x).hom (by infer_instance) (hk x)
  have sec (U : Opens Y) (a : Sec Y U) : ∃ b : Sec X ((Opens.map p).obj U),
      ∀ (x : X) (h : x ∈ (Opens.map p).obj U), X.presheaf.germ _ x h b =
        q x (Y.presheaf.germ U (p x) h a) := by
    apply glue
    intro x
    obtain ⟨t,ht⟩ := hs (p x) (Y.presheaf.germ U (p x) x.property a)
    obtain ⟨V,hv,s,rfl⟩ := Z.presheaf.exists_germ_eq (x := i.base (p x)) t
    obtain ⟨W,hw,j,k,ek⟩ := Y.presheaf.germ_eq (p x) hv x.property (i.c.app (op V) s) a
      ((sg i V (p x) hv s).symm.trans ht)
    have l : (Opens.map p).obj W ≤ (Opens.map f.base).obj V := by
      intro y hy
      change f.base y ∈ V
      rw [← er y]
      exact leOfHom j hy
    refine ⟨_,hw,fun y hy => leOfHom k hy,X.presheaf.map (homOfLE l).op (f.c.app (op V) s),?_⟩
    intro y hy
    erw [TopCat.Presheaf.germ_res_apply,← sg]
    refine (hg y V (leOfHom j hy) (l hy) s).symm.trans (congrArg (q y) ?_)
    erw [sg,← Y.presheaf.germ_res_apply j (p y) hy,ek,TopCat.Presheaf.germ_res_apply]
  obtain ⟨u,eu,hu⟩ := makeHom p q hq sec
  refine ⟨u,extHom ?_ ?_⟩
  · change u.base ≫ i.base = f.base
    rw [eu]
    ext x
    exact er x
  · intro x
    rw [LocallyRingedSpace.stalkMap_comp]
    have H {y z : Y} (e : y = z) (a : St Y y →+* St X x) (b : St Y z →+* St X x)
        (h : HEq a b) : HEq (a.comp (i.stalkMap y).hom) (b.comp (i.stalkMap z).hom) := by
      subst z
      rw [eq_of_heq h]
    exact (H (congrArg (fun t : X.toTopCat ⟶ Y.toTopCat => t x) eu) _ _ (hu x)).trans (eq x)

variable (I : ∀ x : X, Ideal (St X x))
abbrev D := TopCat.of {x : X // I x ≠ ⊤}
abbrev inc : D I ⟶ X.toTopCat := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
abbrev Q (x : D I) := St X x.val ⧸ I x.val
def ev (U : Opens X) (s : Sec X U) (x : D I) (h : x.val ∈ U) : Q I x :=
  Ideal.Quotient.mk _ (X.presheaf.germ U x.val h s)

def pieces (W : Opens (D I)) : Subring (∀ x : W, Q I x.val) where
  carrier := {f | ∀ x : W, ∃ (U : Opens X) (_ : x.val.val ∈ U) (s : Sec X U),
    ∀ (y : W) (h : y.val.val ∈ U), f y = ev I U s y.val h}
  zero_mem' := fun x => ⟨⊤, trivial, 0, fun y h => by simp [ev]⟩
  one_mem' := fun x => ⟨⊤, trivial, 1, fun y h => by simp [ev]⟩
  add_mem' := by
    intro f g hf hg x
    obtain ⟨U,u,a,ha⟩ := hf x
    obtain ⟨V,v,b,hb⟩ := hg x
    refine ⟨U ⊓ V,⟨u,v⟩, X.presheaf.map (homOfLE inf_le_left).op a +
      X.presheaf.map (homOfLE inf_le_right).op b,fun y h => ?_⟩
    rw [Pi.add_apply,ha y h.1,hb y h.2]
    simp [ev,TopCat.Presheaf.germ_res_apply]
  mul_mem' := by
    intro f g hf hg x
    obtain ⟨U,u,a,ha⟩ := hf x
    obtain ⟨V,v,b,hb⟩ := hg x
    refine ⟨U ⊓ V,⟨u,v⟩, X.presheaf.map (homOfLE inf_le_left).op a *
      X.presheaf.map (homOfLE inf_le_right).op b,fun y h => ?_⟩
    rw [Pi.mul_apply,ha y h.1,hb y h.2]
    simp [ev,TopCat.Presheaf.germ_res_apply]
  neg_mem' := by
    intro f hf x
    obtain ⟨U,u,a,ha⟩ := hf x
    exact ⟨U,u,-a,fun y h => by rw [Pi.neg_apply,ha y h]; simp [ev]⟩

def P : PresheafedSpace CommRingCat.{0} where
  carrier := D I
  presheaf := {
    obj := fun W => CommRingCat.of (pieces I W.unop)
    map := fun i => CommRingCat.ofHom {
      toFun := fun f => ⟨fun x => f.val ⟨x,leOfHom i.unop x.property⟩,by
        intro x
        obtain ⟨U,u,a,h⟩ := f.property ⟨x,leOfHom i.unop x.property⟩
        exact ⟨U,u,a,fun y => h ⟨y,leOfHom i.unop y.property⟩⟩⟩
      map_one' := rfl
      map_zero' := rfl
      map_add' _ _ := rfl
      map_mul' _ _ := rfl }
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

lemma sh : (P I).presheaf.IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι W s hs
  change ι → Opens (D I) at W
  have cov (x : ↥(iSup W)) : ∃ i, x.val ∈ W i := Opens.mem_iSup.mp x.property
  choose i hi using cov
  let f (x : ↥(iSup W)) := (s (i x)).val ⟨x.val,hi x⟩
  have eq (x : ↥(iSup W)) (j : ι) (h : x.val ∈ W j) : f x = (s j).val ⟨x.val,h⟩ :=
    congrArg (fun s : pieces I (W (i x) ⊓ W j) => s.val ⟨x.val,hi x,h⟩) (hs (i x) j)
  have hf : f ∈ pieces I (iSup W) := by
    intro x
    obtain ⟨U,u,a,ha⟩ := (s (i x)).property ⟨x.val,hi x⟩
    obtain ⟨V,v,e⟩ := (show IsEmbedding (inc I) from .subtypeVal).isInducing.isOpen_iff.mp
      (show IsOpen (W (i x) : Set (D I)) from (W (i x)).isOpen)
    let L : Opens X := U ⊓ ⟨V,v⟩
    have mem (y : D I) : y.val ∈ V ↔ y ∈ W (i x) := Set.ext_iff.mp e y
    refine ⟨L,⟨u,(mem _).mpr (hi x)⟩,X.presheaf.map (homOfLE inf_le_left).op a,fun y h => ?_⟩
    rw [eq y (i x) ((mem _).mp h.2), ha _ h.1]
    simp [ev,TopCat.Presheaf.germ_res_apply]
  refine ⟨⟨f,hf⟩,fun j => Subtype.ext (funext fun x => eq ⟨x.val,le_iSup W j x.property⟩ j x.property),?_⟩
  intro b hb
  apply Subtype.ext
  funext x
  exact congrArg (fun s : pieces I (W (i x)) => s.val ⟨x.val,hi x⟩) (hb (i x))

def incl : P I ⟶ X.toPresheafedSpace where
  base := inc I
  c := {
    app := fun U => CommRingCat.ofHom {
      toFun := fun a => ⟨fun x => ev I U.unop a x.val x.property,
        fun x => ⟨U.unop,x.property,a,fun _ _ => rfl⟩⟩
      map_one' := by apply Subtype.ext; funext x; simp [ev]
      map_zero' := by apply Subtype.ext; funext x; simp [ev]
      map_add' := by intros; apply Subtype.ext; funext x; simp [ev]
      map_mul' := by intros; apply Subtype.ext; funext x; simp [ev] }
    naturality := by
      intro U V i
      ext a
      apply Subtype.ext
      funext x
      change ev I V.unop (X.presheaf.map i a) x.val x.property = ev I U.unop a x.val (leOfHom i.unop x.property)
      unfold ev
      erw [X.presheaf.germ_res_apply i.unop] }

lemma ig (U : Opens X) (x : D I) (h : x.val ∈ U) (s : Sec X U) :
    (incl I).stalkMap x (X.presheaf.germ U x.val h s) =
      (P I).presheaf.germ ((Opens.map (inc I)).obj U) x h ((incl I).c.app (op U) s) :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (PresheafedSpace.stalkMap_germ (incl I) U x h)) s

lemma sur (x : D I) : Function.Surjective ((incl I).stalkMap x) := by
  intro b
  obtain ⟨W,h,a,rfl⟩ := (P I).presheaf.exists_germ_eq (x := x) b
  obtain ⟨U,u,s,hs⟩ := a.property ⟨x,h⟩
  let V := (Opens.map (inc I)).obj U
  have e : (P I).presheaf.map (homOfLE (inf_le_left : W ⊓ V ≤ W)).op a =
      (P I).presheaf.map (homOfLE (inf_le_right : W ⊓ V ≤ V)).op ((incl I).c.app (op U) s) :=
    Subtype.ext (funext fun y => hs ⟨y.val,y.property.1⟩ y.property.2)
  refine ⟨X.presheaf.germ U x.val u s,?_⟩
  erw [ig,← (P I).presheaf.germ_res_apply (homOfLE (inf_le_left : W ⊓ V ≤ W)) x ⟨h,u⟩ a,
    e, TopCat.Presheaf.germ_res_apply]

lemma qz {R : Type} [CommRing R] (J : Ideal R) (a : R) :
    Ideal.Quotient.mk J a = 0 ↔ a ∈ J := Ideal.Quotient.eq_zero_iff_mem

lemma upper (x : D I) : RingHom.ker ((incl I).stalkMap x).hom ≤ I x.val := by
  intro b hb
  obtain ⟨U,h,a,rfl⟩ := X.presheaf.exists_germ_eq (x := x.val) b
  have e := (ig I U x h a).symm.trans (show (incl I).stalkMap x _ = 0 from hb)
  obtain ⟨W,w,j,k,ek⟩ := (P I).presheaf.germ_eq x h h ((incl I).c.app (op U) a)
    (0 : pieces I ((Opens.map (inc I)).obj U)) (e.trans (map_zero _).symm)
  exact (qz (I x.val) _).mp
    (congrArg (fun s : pieces I W => s.val ⟨x,w⟩) ek)

lemma nt (x : D I) : Nontrivial ((P I).presheaf.stalk x) := by
  by_contra! h
  apply x.property
  rw [Ideal.eq_top_iff_one]
  apply upper I x
  exact Subsingleton.elim _ _

def cut : LocallyRingedSpace :=
  ⟨⟨P I, sh I⟩,fun x => by
    have := nt I x
    exact IsLocalRing.of_surjective' ((incl I).stalkMap x).hom (sur I x)⟩

def ins : cut I ⟶ X :=
  ⟨incl I,fun x => by
    have := nt I x
    exact IsLocalHom.of_surjective _ (sur I x)⟩

variable (i : Y ⟶ Z) (f : X ⟶ Z)
def J (x : X) := (K i (f.base x)).map (f.stalkMap x).hom

lemma killed (x : D (J i f)) :
    K i ((ins (J i f) ≫ f).base x) ≤ RingHom.ker ((ins (J i f) ≫ f).stalkMap x).hom := by
  apply Ideal.span_le.mpr
  rintro a ⟨U,h,s,e,rfl⟩
  change (ins (J i f) ≫ f).stalkMap x (Z.presheaf.germ U _ h s) = 0
  erw [sg]
  suffices (ins (J i f) ≫ f).c.app (op U) s = 0 by rw [this,map_zero]
  apply Subtype.ext
  funext y
  let V := (Opens.map f.base).obj U
  change ev (J i f) V (f.c.app (op U) s) y.val y.property = 0
  apply (qz _ _).mpr
  erw [← sg]
  exact Ideal.mem_map_of_mem _ (kmem i U _ _ s e)

lemma kernel (x : D (J i f)) :
    RingHom.ker ((ins (J i f)).stalkMap x).hom = J i f x.val := by
  refine le_antisymm (upper _ _) (Ideal.map_le_iff_le_comap.mpr ?_)
  have h := killed i f x
  erw [LocallyRingedSpace.stalkMap_comp] at h
  exact h

def finiteLocal : Prop := ∀ x : X, ∃ (U : Opens X) (_ : x ∈ U) (n : ℕ) (s : Fin n → Sec X U),
  ∀ (y : X) (h : y ∈ U), I y = Ideal.span (Set.range fun k => X.presheaf.germ U y h (s k))

lemma pull (L : ∀ z : Z, Ideal (St Z z)) (h : finiteLocal L) :
    finiteLocal (fun x => (L (f.base x)).map (f.stalkMap x).hom) := by
  intro x
  obtain ⟨U,u,n,s,e⟩ := h (f.base x)
  refine ⟨(Opens.map f.base).obj U,u,n,fun k => f.c.app (op U) (s k),fun y hy => ?_⟩
  dsimp only
  rw [e _ hy,Ideal.map_span,← Set.range_comp]
  congr 2
  funext k
  exact sg f U y hy (s k)

section
variable {S T : Scheme.{0}} (g : T ⟶ S) [IsClosedImmersion g]
lemma aff (U : S.affineOpens) (x : S) (hx : x ∈ U.val) :
    K g.toLRSHom x = (g.ker.ideal U).map (S.presheaf.germ U.val x hx).hom := by
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.map_le_iff_le_comap.mpr ?_)
  · rintro a ⟨V,h,s,e,rfl⟩
    obtain ⟨_,⟨W,hw,rfl⟩,w,l⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ (U.val ⊓ (V : S.Opens) : S.Opens) from ⟨hx,h⟩) (U.val ⊓ V).isOpen
    let A : S.affineOpens := ⟨W,hw⟩
    let p : A ≤ U := fun _ h => (l h).1
    let q : W ⟶ (V : S.Opens) := homOfLE fun _ h => (l h).2
    have m : S.presheaf.map q.op s ∈ g.ker.ideal A := by
      rw [Scheme.Hom.ker_apply]
      change g.app W (S.presheaf.map q.op s) = 0
      rw [← CommRingCat.comp_apply,g.naturality,CommRingCat.comp_apply]
      change g.app V s = 0 at e
      rw [e,map_zero]
    have m' := Ideal.mem_map_of_mem (S.presheaf.germ W x w).hom m
    erw [← g.ker.map_ideal p,Ideal.map_map,← CommRingCat.hom_comp,S.presheaf.germ_res] at m'
    erw [← S.presheaf.germ_res_apply q x w s]
    exact m'
  · rw [Scheme.Hom.ker_apply]
    intro a ha
    exact kmem g.toLRSHom U.val x hx a ha

lemma schemeFin [IsLocallyNoetherian S] : finiteLocal (K g.toLRSHom) := by
  intro x
  obtain ⟨_,⟨U,hU,rfl⟩,u,_⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  let A : S.affineOpens := ⟨U,hU⟩
  have : IsNoetherianRing Γ(S,U) := IsLocallyNoetherian.component_noetherian A
  obtain ⟨n,s,hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (g.ker.ideal A))
  change Ideal.span (Set.range s) = g.ker.ideal A at hs
  refine ⟨U,u,n,s,fun y hy => ?_⟩
  erw [aff g A y hy,← hs,Ideal.map_span,← Set.range_comp]
  rfl
end

lemma locus (hi : IsClosedEmbedding i.base) (x : X) :
    J i f x ≠ ⊤ ↔ f.base x ∈ Set.range i.base := by
  constructor
  · intro hn
    by_contra he
    let U : Opens Z := ⟨_,hi.isClosed_range.isOpen_compl⟩
    have e : i.c.app (op U) 1 = 0 := by
      apply extS
      intro y h
      exact False.elim (h ⟨y,rfl⟩)
    have m := Ideal.mem_map_of_mem (f.stalkMap x).hom (kmem i U _ he 1 e)
    rw [map_one,map_one] at m
    exact hn ((Ideal.eq_top_iff_one _).mpr m)
  · intro h
    suffices ∀ z : Z, z ∈ Set.range i.base → K i z ≠ ⊤ by
      exact (lt_of_le_of_lt (Ideal.map_mono (IsLocalRing.le_maximalIdeal (this _ h)))
        (IsLocalRing.map_maximalIdeal_lt_top (f.stalkMap x).hom)).ne
    rintro _ ⟨y,rfl⟩ e
    have h := kle i y
    rw [e,top_le_iff] at h
    exact one_ne_zero ((map_one (i.stalkMap y).hom).symm.trans ((Ideal.eq_top_iff_one _).mp h))

section
variable {n : ℕ} {U : Opens (complexAffine n)}
abbrev H (n : ℕ) := holomorphicSpace n
abbrev germH (z : complexAffine n) (h : z ∈ U) (s : holomorphicSections U) :=
  (H n).presheaf.germ U z h s

lemma unitH (z : complexAffine n) (h : z ∈ U) (s : holomorphicSections U) :
    IsUnit (germH z h s) ↔ s.val ⟨z,h⟩ ≠ 0 := by
  let F := (H n).presheaf
  constructor
  · intro hu
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hu
    obtain ⟨V,v,t,rfl⟩ := F.exists_germ_eq (x := z) b
    let W := U ⊓ V
    have w : z ∈ W := ⟨h,v⟩
    let a : holomorphicSections W := holomorphicRestrict inf_le_left s * holomorphicRestrict inf_le_right t
    have e : F.germ W z w a = F.germ W z w 1 := by
      change F.germ W z w (F.map (homOfLE inf_le_left).op s * F.map (homOfLE inf_le_right).op t) = _
      erw [map_mul,map_one]
      exact (congrArg₂ (· * ·) (F.germ_res_apply (homOfLE inf_le_left) z w s)
        (F.germ_res_apply (homOfLE inf_le_right) z w t)).trans hb
    obtain ⟨L,l,j,k,ek⟩ := F.germ_eq z w w a 1 e
    have e' : s.val ⟨z,h⟩ * t.val ⟨z,v⟩ = 1 :=
      congrArg (fun f : holomorphicSections L => f.val ⟨z,l⟩) ek
    exact left_ne_zero_of_mul_eq_one e'
  · intro hs
    obtain ⟨g,hg,e⟩ := s.property
    have hz : g z ≠ 0 := (e ⟨z,h⟩).symm ▸ hs
    obtain ⟨V,l,v,w⟩ := mem_nhds_iff.mp
      (Filter.inter_mem (U.isOpen.mem_nhds h) ((hg z h).continuousAt.eventually_ne hz))
    let W : Opens (complexAffine n) := ⟨V,v⟩
    have p : W ≤ U := fun _ h => (l h).1
    let b : holomorphicSections W := ⟨fun x => (g x)⁻¹,
      ⟨fun x => (g x)⁻¹, fun y hy => (hg y (p hy)).inv (l hy).2,fun _ => rfl⟩⟩
    have eb : holomorphicRestrict p s * b = 1 := by
      apply Subtype.ext
      funext y
      change s.val ⟨y,p y.property⟩ * (g y)⁻¹ = 1
      rw [← e,mul_inv_cancel₀ (l y.property).2]
    apply isUnit_iff_exists_inv.mpr
    refine ⟨F.germ W z w b,?_⟩
    unfold germH
    exact (congrArg (· * F.germ W z w b) (F.germ_res_apply (homOfLE p) z w s).symm).trans
      ((map_mul (F.germ W z w).hom (F.map (homOfLE p).op s) b).symm.trans
        ((congrArg (F.germ W z w) eb).trans (map_one (F.germ W z w).hom)))

lemma chartUnit {R : CommRingCat.{0}} [Nontrivial R] (z : complexAffine n) (h : z ∈ U)
    (s : holomorphicSections U) (m : (H n).presheaf.stalk z ⟶ R) (hm : Function.Surjective m) :
    ¬ IsUnit (m (germH z h s)) ↔ s.val ⟨z,h⟩ = 0 := by
  have : Nontrivial ((H n).presheaf.stalk z) := m.hom.domain_nontrivial
  have : IsLocalRing ((H n).presheaf.stalk z) := by
    apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
    intro a
    obtain ⟨V,v,t,rfl⟩ := (H n).presheaf.exists_germ_eq (x := z) a
    change holomorphicSections V at t
    by_cases e : t.val ⟨z,v⟩ = 0
    · right
      have u := (unitH z v (1 - t)).mpr (by change 1 - t.val ⟨z,v⟩ ≠ 0; simp [e])
      unfold germH at u
      erw [map_sub,map_one] at u
      exact u
    exact Or.inl ((unitH z v t).mpr e)
  have := IsLocalHom.of_surjective m.hom hm
  exact not_congr ((isUnit_map_iff m.hom _).trans (unitH z h s)) |>.trans not_not
end

section
variable {n : ℕ} (j : X.toPresheafedSpace ⟶ H n)
lemma localLift (hj : IsEmbedding j.base) (x : X) (hs : Function.Surjective (j.stalkMap x))
    (V : Opens X) (v : x ∈ V) (s : Sec X V) :
    ∃ (W : Opens (complexAffine n)) (_ : j.base x ∈ W) (a : holomorphicSections W),
      ∀ (y : X) (h : j.base y ∈ W), ∃ hy : y ∈ V,
        j.stalkMap y (germH _ h a) = X.presheaf.germ V y hy s := by
  obtain ⟨b,hb⟩ := hs (X.presheaf.germ V x v s)
  obtain ⟨U,u,t,rfl⟩ := (H n).presheaf.exists_germ_eq (x := j.base x) b
  have E (y : X) (h : j.base y ∈ U) :
      j.stalkMap y (germH _ h t) = X.presheaf.germ _ y h (j.c.app (op U) t) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (PresheafedSpace.stalkMap_germ j U y h)) t
  obtain ⟨L,l,p,q,e⟩ := X.presheaf.germ_eq x u v (j.c.app (op U) t) s ((E x u).symm.trans hb)
  obtain ⟨B,hB,eB⟩ := hj.isInducing.isOpen_iff.mp L.isOpen
  let W : Opens (complexAffine n) := U ⊓ ⟨B,hB⟩
  have m (y : X) : j.base y ∈ B ↔ y ∈ L := Set.ext_iff.mp eB y
  let r : W ⟶ U := homOfLE inf_le_left
  refine ⟨W,⟨u,(m x).mpr l⟩,(H n).presheaf.map r.op t,fun y h => ?_⟩
  have hy := (m y).mp h.2
  refine ⟨leOfHom q hy,?_⟩
  unfold germH
  erw [TopCat.Presheaf.germ_res_apply]
  exact (E y h.1).trans ((X.presheaf.germ_res_apply p y hy _).symm.trans
    ((congrArg (X.presheaf.germ _ y hy) e).trans (X.presheaf.germ_res_apply q y hy _)))

lemma liftIdeal (hj : IsEmbedding j.base) (x : X) (hs : Function.Surjective (j.stalkMap x))
    (hf : finiteLocal I) :
    ∃ (W : Opens (complexAffine n)) (_ : j.base x ∈ W) (m : ℕ) (a : Fin m → holomorphicSections W),
      ∀ (y : X) (h : j.base y ∈ W),
        I y = Ideal.span (Set.range fun k => j.stalkMap y (germH _ h (a k))) := by
  obtain ⟨V,v,m,s,e⟩ := hf x
  choose L l b hb using fun k => localLift j hj x hs V v (s k)
  obtain ⟨B,hB,eB⟩ := hj.isInducing.isOpen_iff.mp V.isOpen
  have mem (y : X) : j.base y ∈ B ↔ y ∈ V := Set.ext_iff.mp eB y
  let W : Opens (complexAffine n) := ⟨B,hB⟩ ⊓ iInf L
  let p (k) : W ⟶ L k := homOfLE (inf_le_right.trans (iInf_le L k))
  have w : j.base x ∈ W := by
    refine ⟨(mem _).mpr v,?_⟩
    rw [Opens.coe_iInf]
    exact Set.mem_iInter.mpr l
  refine ⟨W,w,m,fun k => holomorphicRestrict (leOfHom (p k)) (b k),fun y h => ?_⟩
  rw [e y ((mem y).mp h.1)]
  congr 2
  funext k
  obtain ⟨hy,eq⟩ := hb k y (leOfHom (p k) h)
  exact eq.symm.trans (congrArg (j.stalkMap y)
    ((H n).presheaf.germ_res_apply (p k) _ h (b k)).symm)
end

lemma properSpan {R : Type} [CommRing R] [IsLocalRing R] {ι : Type} (a : ι → R) :
    Ideal.span (Set.range a) ≠ ⊤ ↔ ∀ k, ¬ IsUnit (a k) := by
  constructor
  · intro h k u
    exact h (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self k)) u)
  · intro h
    refine (lt_of_le_of_lt (Ideal.span_le.mpr ?_) (IsLocalRing.maximalIdeal.isMaximal R).lt_top).ne
    rintro _ ⟨k,rfl⟩
    exact h k

lemma joinSpan {R S : Type} [CommRing R] [CommRing S] (p : R →+* S)
    (hp : Function.Surjective p) {ι κ : Type} (a : ι → R) (b : κ → R)
    (he : RingHom.ker p = Ideal.span (Set.range a)) :
    Ideal.comap p (Ideal.span (Set.range fun k => p (b k))) =
      Ideal.span (Set.range (Sum.elim a b)) := by
  rw [show (fun k => p (b k)) = p ∘ b from rfl,Set.range_comp,← Ideal.map_span,
    Ideal.comap_map_of_surjective _ hp,← RingHom.ker_eq_comap_bot,he,sup_comm,← Ideal.span_union]
  congr 1
  ext x
  simp [Set.mem_range]

lemma refineChart {n r : ℕ} (j : X.toPresheafedSpace ⟶ H n)
    (hj : IsEmbedding j.base) (x : X) (hf : finiteLocal I)
    (U : Opens (complexAffine n)) (g : Fin r → holomorphicSections U)
    (hr : ∀ z : complexAffine n, z ∈ Set.range j.base ↔ ∃ hz : z ∈ U, ∀ k, (g k).val ⟨z,hz⟩ = 0)
    (hs : ∀ y : X, ∃ hy : j.base y ∈ U, Function.Surjective (j.stalkMap y) ∧
        RingHom.ker (j.stalkMap y).hom = Ideal.span (Set.range fun k => germH _ hy (g k))) :
    ∃ (W : Opens (complexAffine n)) (_ : j.base x ∈ W) (m : ℕ) (b : Fin m → holomorphicSections W),
      (∀ z : complexAffine n, (z ∈ W ∧ ∃ y : X, j.base y = z ∧ I y ≠ ⊤) ↔
        ∃ hz : z ∈ W, ∀ k, (b k).val ⟨z,hz⟩ = 0) ∧
      ∀ (y : X) (h : j.base y ∈ W), Ideal.comap (j.stalkMap y).hom (I y) =
        Ideal.span (Set.range fun k => germH _ h (b k)) := by
  obtain ⟨V,v,m,a,e⟩ := liftIdeal I j hj x (hs x).choose_spec.1 hf
  let W := U ⊓ V
  let d : Fin r ⊕ Fin m → holomorphicSections W :=
    Sum.elim (fun k => holomorphicRestrict inf_le_left (g k))
      (fun k => holomorphicRestrict inf_le_right (a k))
  let t := (finSumFinEquiv (m := r) (n := m)).symm
  have E (y : X) (h : j.base y ∈ V) :
      I y ≠ ⊤ ↔ ∀ k, (a k).val ⟨j.base y,h⟩ = 0 := by
    rw [e y h,properSpan]
    exact forall_congr' fun k => chartUnit _ h (a k) (j.stalkMap y) (hs y).choose_spec.1
  refine ⟨W,⟨(hs x).choose,v⟩,r+m,d ∘ t,?_,?_⟩
  · intro z
    constructor
    · rintro ⟨w,y,rfl,h⟩
      obtain ⟨u,eu⟩ := (hr _).mp ⟨y,rfl⟩
      refine ⟨w,fun k => ?_⟩
      change (d (t k)).val _ = _
      cases t k with
      | inl l => exact eu l
      | inr l => exact (E y w.2).mp h l
    · rintro ⟨w,h⟩
      have h' (l) : (d l).val ⟨z,w⟩ = 0 := by
        obtain ⟨k,rfl⟩ := t.surjective l
        exact h k
      obtain ⟨y,rfl⟩ := (hr z).mpr ⟨w.1,fun k => h' (.inl k)⟩
      exact ⟨w,y,rfl,(E y w.2).mpr fun k => h' (.inr k)⟩
  · intro y h
    obtain ⟨u,s,ker⟩ := hs y
    rw [e y h.2]
    refine (joinSpan (j.stalkMap y).hom s _ (fun k => germH _ h.2 (a k)) ker).trans ?_
    have eq : (fun k => germH _ h ((d ∘ t) k)) =
        (Sum.elim (fun k => germH _ u (g k)) (fun k => germH _ h.2 (a k))) ∘ t := by
      funext k
      simp only [Function.comp_apply]
      cases t k with
      | inl l => exact (H n).presheaf.germ_res_apply (homOfLE inf_le_left) _ h (g l)
      | inr l => exact (H n).presheaf.germ_res_apply (homOfLE inf_le_right) _ h (a l)
    rw [eq,t.surjective.range_comp]

abbrev res (V : Opens X) := X.restrict (Opens.isOpenEmbedding V)
abbrev oi (V : Opens X) : res V ⟶ X := X.ofRestrict (Opens.isOpenEmbedding V)

lemma bij (V : Opens X) (x : res V) : Function.Bijective ((oi V).stalkMap x) := by
  unfold oi
  erw [← LocallyRingedSpace.restrictStalkIso_inv_eq_ofRestrict]
  exact ConcreteCategory.bijective_of_isIso (X.restrictStalkIso (Opens.isOpenEmbedding V) x).inv

lemma toOpen (V : Opens Z) (h : ∀ x : X, f.base x ∈ V) :
    ∃ l : X ⟶ res V, l ≫ oi V = f := by
  apply factor (oi V) (IsEmbedding.subtypeVal) (fun x => (bij V x).2) f
  · exact fun x => ⟨⟨f.base x,h x⟩,rfl⟩
  · intro x
    let y : res V := ⟨f.base x,h x⟩
    have e := kle (oi V) y
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (bij V y).1] at e
    exact e.trans bot_le

def good (d : Y ⟶ X) := ∀ y : Y, Function.Surjective (d.stalkMap y) ∧
  RingHom.ker (d.stalkMap y).hom = I (d.base y)

lemma restrictGood (d : Y ⟶ X) (hd : good I d)
    (V : Opens X) (W : Opens Y) (l : res W ⟶ res V) (e : l ≫ oi V = oi W ≫ d) :
    good (fun y => (I ((oi V).base y)).map ((oi V).stalkMap y).hom) l := by
  have h : good I (oi W ≫ d) := by
    intro x
    rw [LocallyRingedSpace.stalkMap_comp]
    refine ⟨(bij W x).2.comp (hd _).1,?_⟩
    exact (RingHom.ker_comp_of_injective _ (bij W x).1).trans (hd _).2
  rw [← e] at h
  intro x
  specialize h x
  rw [LocallyRingedSpace.stalkMap_comp] at h
  refine ⟨Function.Surjective.of_comp h.1,?_⟩
  change _ = Ideal.map _ (I ((l ≫ oi V).base x))
  rw [← h.2]
  exact (Ideal.map_comap_of_surjective _ (bij V _).2 _).symm

lemma compH {n : ℕ} (d : Y ⟶ X) (j : X.toPresheafedSpace ⟶ H n) (y : Y) :
    (d.toHom ≫ j).stalkMap y = j.stalkMap (d.base y) ≫ d.stalkMap y := by
  ext a
  obtain ⟨U,h,s,rfl⟩ := (H n).presheaf.exists_germ_eq (x := j.base (d.base y)) a
  have E (T : LocallyRingedSpace.{0}) (k : T.toPresheafedSpace ⟶ H n) (x : T) (u : k.base x ∈ U) :
      k.stalkMap x ((H n).presheaf.germ U _ u s) = T.presheaf.germ _ x u (k.c.app (op U) s) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (PresheafedSpace.stalkMap_germ k U x u)) s
  exact (E Y (d.toHom ≫ j) y h).trans ((sg d _ y h (j.c.app (op U) s)).symm.trans
    (congrArg (d.stalkMap y) (E X j _ h).symm))

lemma analyticCut (a : Scalars X) (ha : IsComplexAnalytic X a)
    (hf : finiteLocal I) (hd : good I (ins I)) :
    IsComplexAnalytic (cut I) (a ≫ LocallyRingedSpace.Γ.map (ins I).op) := by
  intro x
  obtain ⟨V,v,n,r,U,g,j,hj,hr,hs,hc⟩ := ha x.val
  let L (y : res V) := (I y.val).map ((oi V).stalkMap y).hom
  have eq (y : res V) : L y ≠ ⊤ ↔ I y.val ≠ ⊤ := by
    constructor
    · intro h e
      apply h
      unfold L
      erw [e,Ideal.map_top]
    · intro h
      exact (lt_of_le_of_lt (Ideal.map_mono (IsLocalRing.le_maximalIdeal h))
        (IsLocalRing.map_maximalIdeal_lt_top ((oi V).stalkMap y).hom)).ne
  obtain ⟨W,w,m,b,hb,hk⟩ := refineChart L j hj ⟨x.val,v⟩ (pull (oi V) I hf) U g hr hs
  obtain ⟨B,hB,eB⟩ := (show IsEmbedding (oi V).base from .subtypeVal).isInducing.isOpen_iff.mp
    ((Opens.map j.base).obj W).isOpen
  have mem (y : res V) : y.val ∈ B ↔ j.base y ∈ W := Set.ext_iff.mp eB y
  let T := (Opens.map (ins I).base).obj (V ⊓ ⟨B,hB⟩)
  obtain ⟨l,e⟩ := toOpen (oi T ≫ ins I) V (fun y => y.property.1)
  have el (y : res T) : (l.base y).val = y.val.val :=
    congrArg (fun t : res T ⟶ X => t.base y) e
  have hw (y : res T) : j.base (l.base y) ∈ W :=
    (mem _).mp (by rw [el]; exact y.property.2)
  have hl : good L l := restrictGood I (ins I) hd V T l e
  refine ⟨T,⟨v,(mem _).mpr w⟩,n,m,W,b,l.toHom ≫ j,?_,?_,?_,?_⟩
  · have emb : IsEmbedding (l ≫ oi V).base := by
      rw [e]
      exact (show IsEmbedding (ins I).base from .subtypeVal).comp
        (show IsEmbedding (oi T).base from .subtypeVal)
    exact hj.comp (IsEmbedding.of_comp l.base.hom.continuous (oi V).base.hom.continuous emb)
  · intro z
    rw [← hb]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨hw y,l.base y,rfl,(eq _).mpr (by rw [el]; exact y.val.property)⟩
    · rintro ⟨w,y,rfl,h⟩
      let t : res T := ⟨⟨y.val,(eq y).mp h⟩,y.property,(mem y).mpr w⟩
      exact ⟨t,congrArg j.base (show l.base t = y from Subtype.ext (el t))⟩
  · intro y
    refine ⟨hw y,?_,?_⟩
    · erw [compH]
      exact (hl y).1.comp (hs _).choose_spec.1
    · erw [compH]
      exact (congrArg (Ideal.comap (j.stalkMap (l.base y)).hom) (hl y).2).trans (hk _ (hw y))
  · rw [op_comp,Functor.map_comp,← Category.assoc,hc]
    change (a ≫ LocallyRingedSpace.Γ.map (oi V).op) ≫ LocallyRingedSpace.Γ.map l.op =
      (a ≫ LocallyRingedSpace.Γ.map (ins I).op) ≫ LocallyRingedSpace.Γ.map (oi T).op
    rw [Category.assoc,Category.assoc,← Functor.map_comp,← Functor.map_comp,← op_comp,← op_comp,e]

lemma cancel (hi : IsEmbedding i.base) (hs : ∀ y, Function.Surjective (i.stalkMap y))
    {u v : X ⟶ Y} (e : u ≫ i = v ≫ i) : u = v := by
  have E (x : X) : u.base x = v.base x :=
    hi.injective (congrArg (fun t : X ⟶ Z => t.base x) e)
  refine extHom (by ext x; exact E x) fun x => ?_
  have h : HEq ((u ≫ i).stalkMap x).hom ((v ≫ i).stalkMap x).hom := by rw [e]
  rw [LocallyRingedSpace.stalkMap_comp,LocallyRingedSpace.stalkMap_comp] at h
  have aux {a b : Y} (e : a = b) (p : St Y a →+* St X x) (q : St Y b →+* St X x)
      (h : HEq (p.comp (i.stalkMap a).hom) (q.comp (i.stalkMap b).hom)) : HEq p q := by
    subst b
    apply heq_of_eq
    ext z
    obtain ⟨t,rfl⟩ := hs a z
    exact DFunLike.congr_fun (eq_of_heq h) t
  exact aux (E x) _ _ h

lemma immersion (hi : IsClosedEmbedding i.base) (hs : ∀ y, Function.Surjective (i.stalkMap y)) :
    analyticImmersion i := by
  refine ⟨hi.isEmbedding, (TopCat.Presheaf.isLocallySurjective_iff i.c).mpr ?_⟩
  intro U t z hz
  change Sec Y ((Opens.map i.base).obj U) at t
  by_cases h : z ∈ Set.range i.base
  · obtain ⟨y,rfl⟩ := h
    obtain ⟨b,hb⟩ := hs y (Y.presheaf.germ _ y hz t)
    obtain ⟨V,v,s,rfl⟩ := Z.presheaf.exists_germ_eq (x := i.base y) b
    obtain ⟨W,w,j,k,e⟩ := Y.presheaf.germ_eq y v hz (i.c.app (op V) s) t
      ((sg i V y v s).symm.trans hb)
    obtain ⟨B,hB,eB⟩ := hi.isEmbedding.isInducing.isOpen_iff.mp W.isOpen
    have mem (x : Y) : i.base x ∈ B ↔ x ∈ W := Set.ext_iff.mp eB x
    let L : Opens Z := (U ⊓ V) ⊓ ⟨B,hB⟩
    let l : L ≤ U := inf_le_left.trans inf_le_left
    let r : L ≤ V := inf_le_left.trans inf_le_right
    refine ⟨L,l,⟨Z.presheaf.map (homOfLE r).op s,?_⟩,⟨hz,v⟩,(mem _).mpr w⟩
    change _ = Y.presheaf.map ((Opens.map i.base).map (homOfLE l)).op t
    apply extS
    intro x hx
    have hw := (mem x).mp hx.2
    erw [← sg,TopCat.Presheaf.germ_res_apply,sg,TopCat.Presheaf.germ_res_apply]
    exact (Y.presheaf.germ_res_apply j x hw _).symm.trans
      ((congrArg (Y.presheaf.germ W x hw) e).trans (Y.presheaf.germ_res_apply k x hw _))
  · let V : Opens Z := U ⊓ ⟨_,hi.isClosed_range.isOpen_compl⟩
    refine ⟨V,inf_le_left,⟨0,?_⟩,hz,h⟩
    apply extS
    intro y hy
    exact False.elim (hy.2 ⟨y,rfl⟩)

lemma retractImm {T : LocallyRingedSpace.{0}} (m : Y ⟶ X) (d : T ⟶ X)
    (hd : IsClosedEmbedding d.base) (hs : ∀ t, Function.Surjective (d.stalkMap t))
    (v : Y ⟶ T) (l : T ⟶ Y) (e : v ≫ l = 𝟙 Y) (a : l ≫ m = d) :
    analyticImmersion m := by
  have b : v ≫ d = m := by rw [← a,← Category.assoc,e,Category.id_comp]
  have hv : IsEmbedding v.base := by
    have H : IsEmbedding (v ≫ l).base := by rw [e]; exact IsEmbedding.id
    exact IsEmbedding.of_comp v.base.hom.continuous l.base.hom.continuous H
  rw [← b]
  apply immersion
  · refine ⟨hd.isEmbedding.comp hv,?_⟩
    rw [b]
    have r : Set.range m.base = Set.range d.base := by
      apply Set.Subset.antisymm
      · rw [← b]
        rintro _ ⟨y,rfl⟩
        exact ⟨v.base y,rfl⟩
      · rw [← a]
        rintro _ ⟨t,rfl⟩
        exact ⟨l.base t,rfl⟩
    rw [r]
    exact hd.isClosed_range
  · intro y
    have H : Function.Surjective ((v ≫ l).stalkMap y) := by
      rw [e,LocallyRingedSpace.stalkMap_id]
      exact Function.surjective_id
    rw [LocallyRingedSpace.stalkMap_comp] at H ⊢
    exact (show Function.Surjective (v.stalkMap y) from Function.Surjective.of_comp H).comp (hs _)

lemma liftCut (hi : IsClosedEmbedding i.base)
    {T : LocallyRingedSpace.{0}} (g : T ⟶ Y) (m : T ⟶ X) (e : m ≫ f = g ≫ i) :
    ∃ v : T ⟶ cut (J i f), v ≫ ins (J i f) = m := by
  apply factor (ins (J i f)) .subtypeVal (sur _) m
  · intro t
    refine ⟨⟨m.base t,(locus i f hi _).mpr ⟨g.base t,?_⟩⟩,rfl⟩
    exact congrArg (fun k : T ⟶ Z => k.base t) e.symm
  · intro t
    have h : K i ((m ≫ f).base t) ≤ RingHom.ker ((m ≫ f).stalkMap t).hom := by
      rw [e,LocallyRingedSpace.stalkMap_comp]
      intro a ha
      change g.stalkMap t (i.stalkMap (g.base t) a) = 0
      rw [show i.stalkMap (g.base t) a = 0 from kle i _ ha,map_zero]
    rw [LocallyRingedSpace.stalkMap_comp] at h
    let x : D (J i f) := ⟨m.base t,(locus i f hi _).mpr
      ⟨g.base t,congrArg (fun k : T ⟶ Z => k.base t) e.symm⟩⟩
    exact (kle (ins (J i f)) x).trans ((upper _ x).trans (Ideal.map_le_iff_le_comap.mpr h))

lemma closedCut (hi : IsClosedEmbedding i.base) : IsClosedEmbedding (ins (J i f)).base := by
  refine ⟨.subtypeVal,?_⟩
  have e : Set.range (ins (J i f)).base = f.base ⁻¹' Set.range i.base := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact (locus i f hi _).mp y.property
    · intro h
      exact ⟨⟨x,(locus i f hi x).mpr h⟩,rfl⟩
  rw [e]
  exact hi.isClosed_range.preimage f.base.hom.continuous

lemma overComp {a : Scalars X} {b : Scalars Y} {c : Scalars Z} {u : X ⟶ Y} {v : Y ⟶ Z}
    (hu : IsOverComplex a b u) (hv : IsOverComplex b c v) : IsOverComplex a c (u ≫ v) := by
  unfold IsOverComplex at *
  rw [op_comp,Functor.map_comp,← Category.assoc,hv,hu]

lemma overLeft {a : Scalars X} {b : Scalars Y} {c : Scalars Z} {u : X ⟶ Y} {v : Y ⟶ Z}
    (h : IsOverComplex a c (u ≫ v)) (hv : IsOverComplex b c v) : IsOverComplex a b u := by
  unfold IsOverComplex at *
  rwa [op_comp,Functor.map_comp,← Category.assoc,hv] at h

lemma compare {b : Scalars Y} {c : Scalars Z} (hi : IsClosedEmbedding i.base)
    (hs : ∀ y, Function.Surjective (i.stalkMap y)) (hf : finiteLocal (K i))
    (h : IsOverComplex b c i) (A : Analytification Z c) (B : Analytification Y b) :
    analyticImmersion (B.map A i h) := by
  let m := B.map A i h
  have hm : IsOverComplex B.constants A.constants m ∧
      m ≫ A.comparison = B.comparison ≫ i :=
    (A.universal _ _ B.analytic _ (overComp B.overComplex h)).exists.choose_spec
  let L := J i A.comparison
  let d := ins L
  let a := A.constants ≫ LocallyRingedSpace.Γ.map d.op
  have hd : IsOverComplex a A.constants d := rfl
  have ha : IsComplexAnalytic (cut L) a :=
    analyticCut L _ A.analytic (pull A.comparison _ hf) fun x => ⟨sur L x,kernel _ _ x⟩
  obtain ⟨u,eu⟩ := factor i hi.isEmbedding hs (d ≫ A.comparison)
    (fun x => (locus i A.comparison hi _).mp x.property) (killed i A.comparison)
  have hu : IsOverComplex a b u := overLeft (v := i) (by rw [eu]; exact overComp hd A.overComplex) h
  obtain ⟨l,⟨hl,el⟩,_⟩ := B.universal _ _ ha u hu
  have em : l ≫ m = d := by
    apply (A.universal _ _ ha _ (overComp hd A.overComplex)).unique
    · exact ⟨overComp hl hm.1,by rw [Category.assoc,hm.2,← Category.assoc,el,eu]⟩
    · exact ⟨hd,rfl⟩
  obtain ⟨v,ev⟩ := liftCut i A.comparison hi B.comparison m hm.2
  have hv : IsOverComplex B.constants a v := overLeft (v := d) (by rw [ev]; exact hm.1) hd
  refine retractImm m d (closedCut i A.comparison hi) (sur L) v l ?_ em
  apply (B.universal _ _ B.analytic _ B.overComplex).unique
  · refine ⟨overComp hv hl,cancel i hi.isEmbedding hs ?_⟩
    rw [Category.assoc v l B.comparison,el,Category.assoc,eu,← Category.assoc,ev,hm.2]
  · exact ⟨by unfold IsOverComplex; rw [op_id,LocallyRingedSpace.Γ.map_id,Category.comp_id],Category.id_comp _⟩

end Helper

theorem OMA.solution : type_of% @OMA.S_mo_127218.main := by
  intro X Y p hp hq i hi A B
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  exact Helper.compare i.toLRSHom i.isClosedEmbedding i.stalkMap_surjective
    (Helper.schemeFin i) _ A B
