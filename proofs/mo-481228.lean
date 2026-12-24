import OMAStatements.S_mo_481228

open CategoryTheory CategoryTheory.Limits Opposite SSet
open scoped Simplicial ZeroObject
open OMA.S_mo_481228

namespace OMA.P_mo_481228

noncomputable section

variable {J K A C : Type} [SmallCategory J] [SmallCategory K] [SmallCategory A]
  [SmallCategory C]

def fromNerve (h : nerve J ⟶ nerve C) : J ⥤ C :=
  (nerveFunctor.fullyfaithful.preimage (X := Cat.of J) (Y := Cat.of C) h).toFunctor

@[simp] lemma nerve_from (h : nerve J ⟶ nerve C) : nerveMap (fromNerve h) = h :=
  nerveFunctor.fullyfaithful.map_preimage (X := Cat.of J) (Y := Cat.of C) h

lemma nerve_inj {F G : J ⥤ C} (h : nerveMap F = nerveMap G) : F = G :=
  congrArg Cat.Hom.toFunctor (nerveFunctor.fullyfaithful.map_injective
    (f := F.toCatHom) (g := G.toCatHom) h)

@[simp] lemma from_nerve (F : J ⥤ C) : fromNerve (nerveMap F) = F :=
  nerve_inj (nerve_from _)

abbrev joinTrans (F : J ⥤ C) (G : A ⥤ C) :=
  CategoryTheory.Prod.fst J A ⋙ F ⟶ CategoryTheory.Prod.snd J A ⋙ G

def dataTrans (H : Join J A ⥤ C) :
    joinTrans (Join.inclLeft J A ⋙ H) (Join.inclRight J A ⋙ H) :=
  Functor.whiskerRight (Join.edgeTransform J A) H

lemma dep_congr {T : Sort*} {U : T → Sort*} (f : ∀ t, U t) {a b : T}
    (h : a = b) : HEq (f a) (f b) := by
  subst b
  rfl

lemma join_ext {F G : Join J A ⥤ C}
    (l : Join.inclLeft J A ⋙ F = Join.inclLeft J A ⋙ G)
    (r : Join.inclRight J A ⋙ F = Join.inclRight J A ⋙ G)
    (e : ∀ j a, HEq (F.map (Join.edge j a)) (G.map (Join.edge j a))) : F = G := by
  apply Functor.hext
  · intro x
    cases x with
    | left j => exact Functor.congr_obj l j
    | right a => exact Functor.congr_obj r a
  · intro x y f
    cases f using Join.homInduction with
    | left j j' f => exact dep_congr (fun H : J ⥤ C => H.map f) l
    | right a a' f => exact dep_congr (fun H : A ⥤ C => H.map f) r
    | edge j a => exact e j a

def joinFamily (F : J ⥤ C) (G : A ⥤ C) (α : joinTrans F G) (a : A) :
    F ⟶ (Functor.const J).obj (G.obj a) where
  app j := α.app (j, a)
  naturality j k f := by
    simpa using α.naturality (X := (j,a)) (Y := (k,a)) (f, 𝟙 a)

def cojoinFamily (G : A ⥤ C) (F : J ⥤ C) (α : joinTrans G F) (a : A) :
    (Functor.const J).obj (G.obj a) ⟶ F where
  app j := α.app (a, j)
  naturality j k f := by
    simpa using α.naturality (X := (a,j)) (Y := (a,k)) (𝟙 a, f)

def RightUP (i : J ⥤ K) (F : K ⥤ C) : Prop :=
  ∀ z : C, Function.Bijective
    (fun α : F ⟶ (Functor.const K).obj z => Functor.whiskerLeft i α)

def LeftUP (i : J ⥤ K) (F : K ⥤ C) : Prop :=
  ∀ z : C, Function.Bijective
    (fun α : (Functor.const K).obj z ⟶ F => Functor.whiskerLeft i α)

def joinRestrict (i : J ⥤ K) {F : K ⥤ C} {G : A ⥤ C} (α : joinTrans F G) :
    joinTrans (i ⋙ F) G where
  app p := α.app (i.obj p.1, p.2)
  naturality p q f := α.naturality (X := (i.obj p.1,p.2)) (Y := (i.obj q.1,q.2))
    (i.map f.1, f.2)

def cojoinRestrict (i : J ⥤ K) {G : A ⥤ C} {F : K ⥤ C} (α : joinTrans G F) :
    joinTrans G (i ⋙ F) where
  app p := α.app (p.1, i.obj p.2)
  naturality p q f := α.naturality (X := (p.1,i.obj p.2)) (Y := (q.1,i.obj q.2))
    (f.1, i.map f.2)

lemma joinRestrict_bijective {i : J ⥤ K} {F : K ⥤ C} {G : A ⥤ C}
    (h : RightUP i F) : Function.Bijective (joinRestrict i (F := F) (G := G)) := by
  constructor
  · intro α β hab
    ext ⟨k,a⟩
    have eq : joinFamily F G α a = joinFamily F G β a :=
      (h _).1 (congrArg (fun γ => joinFamily (i ⋙ F) G γ a) hab)
    exact congrArg (fun τ => τ.app k) eq
  · intro β
    let α a := (h (G.obj a)).2 (joinFamily (i ⋙ F) G β a) |>.choose
    have fac (j : J) (a : A) : (α a).app (i.obj j) = β.app (j,a) :=
      congrArg (fun τ => τ.app j) ((h (G.obj a)).2 (joinFamily (i ⋙ F) G β a)).choose_spec
    have compat {a b : A} (g : a ⟶ b) :
        α a ≫ (Functor.const K).map (G.map g) = α b := by
      apply (h (G.obj b)).1
      ext j
      have w := β.naturality (X := (j,a)) (Y := (j,b)) (𝟙 j, g)
      simpa [fac, CategoryTheory.Prod.fst, CategoryTheory.Prod.snd] using w.symm
    refine ⟨{ app := fun p => (α p.2).app p.1, naturality := ?_ }, ?_⟩
    · rintro ⟨k,a⟩ ⟨l,b⟩ ⟨f,g⟩
      change F.map f ≫ (α b).app l = (α a).app k ≫ G.map g
      have w₁ := (α b).naturality f
      have w₂ := congrArg (fun τ => τ.app k) (compat g)
      exact (w₁.trans (Category.comp_id _)).trans w₂.symm
    · ext ⟨j,a⟩
      exact fac j a

lemma cojoinRestrict_bijective {i : J ⥤ K} {F : K ⥤ C} {G : A ⥤ C}
    (h : LeftUP i F) : Function.Bijective (cojoinRestrict i (F := F) (G := G)) := by
  constructor
  · intro α β hab
    ext ⟨a,k⟩
    have eq : cojoinFamily G F α a = cojoinFamily G F β a :=
      (h _).1 (congrArg (fun γ => cojoinFamily G (i ⋙ F) γ a) hab)
    exact congrArg (fun τ => τ.app k) eq
  · intro β
    let α a := (h (G.obj a)).2 (cojoinFamily G (i ⋙ F) β a) |>.choose
    have fac (j : J) (a : A) : (α a).app (i.obj j) = β.app (a,j) :=
      congrArg (fun τ => τ.app j) ((h (G.obj a)).2 (cojoinFamily G (i ⋙ F) β a)).choose_spec
    have compat {a b : A} (g : a ⟶ b) :
        (Functor.const K).map (G.map g) ≫ α b = α a := by
      apply (h (G.obj a)).1
      ext j
      have w := β.naturality (X := (a,j)) (Y := (b,j)) (g, 𝟙 j)
      simpa [fac, CategoryTheory.Prod.fst, CategoryTheory.Prod.snd] using w
    refine ⟨{ app := fun p => (α p.1).app p.2, naturality := ?_ }, ?_⟩
    · rintro ⟨a,k⟩ ⟨b,l⟩ ⟨g,f⟩
      have w₁ := (α a).naturality f
      have w₂ := congrArg (fun τ => τ.app l) (compat g)
      simpa using (by
        change G.map g ≫ (α b).app l = (α a).app k ≫ F.map f
        exact w₂.trans ((Category.id_comp _).symm.trans w₁))
    · ext ⟨a,j⟩
      exact fac j a

lemma joinRestrict_heq {i : J ⥤ K} {F : K ⥤ C} {G G' : A ⥤ C}
    (h : RightUP i F) (r : G = G') {α : joinTrans F G} {β : joinTrans F G'}
    (e : HEq (joinRestrict i α) (joinRestrict i β)) (k : K) (a : A) :
    HEq (α.app (k,a)) (β.app (k,a)) := by
  subst G'
  exact dep_congr (fun τ => τ.app (k,a)) ((joinRestrict_bijective h).1 (eq_of_heq e))

lemma cojoinRestrict_heq {i : J ⥤ K} {F : K ⥤ C} {G G' : A ⥤ C}
    (h : LeftUP i F) (r : G = G') {α : joinTrans G F} {β : joinTrans G' F}
    (e : HEq (cojoinRestrict i α) (cojoinRestrict i β)) (a : A) (k : K) :
    HEq (α.app (a,k)) (β.app (a,k)) := by
  subst G'
  exact dep_congr (fun τ => τ.app (a,k)) ((cojoinRestrict_bijective h).1 (eq_of_heq e))

def joinDataLeft (F : J ⥤ C) (H : Join J A ⥤ C)
    (w : Join.inclLeft J A ⋙ H = F) : joinTrans F (Join.inclRight J A ⋙ H) :=
  w ▸ dataTrans H

def joinDataRight (F : J ⥤ C) (H : Join A J ⥤ C)
    (w : Join.inclRight A J ⋙ H = F) : joinTrans (Join.inclLeft A J ⋙ H) F :=
  w ▸ dataTrans H

lemma left_data_heq (F : J ⥤ C) (H : Join J A ⥤ C)
    (w : Join.inclLeft J A ⋙ H = F) (j : J) (a : A) :
    HEq (H.map (Join.edge j a)) ((joinDataLeft F H w).app (j, a)) := by
  subst F
  rfl

lemma right_data_heq (F : J ⥤ C) (H : Join A J ⥤ C)
    (w : Join.inclRight A J ⋙ H = F) (j : J) (a : A) :
    HEq (H.map (Join.edge a j)) ((joinDataRight F H w).app (a, j)) := by
  subst F
  rfl

lemma left_restrict_data (i : J ⥤ K) (F : K ⥤ C) (H : Join K A ⥤ C)
    (w : Join.inclLeft K A ⋙ H = F) :
    joinDataLeft (i ⋙ F) (Join.mapPair i (𝟭 A) ⋙ H)
      (by change i ⋙ (Join.inclLeft K A ⋙ H) = i ⋙ F; rw [w]) =
    joinRestrict i (joinDataLeft F H w) := by
  subst F
  rfl

lemma right_restrict_data (i : J ⥤ K) (F : K ⥤ C) (H : Join A K ⥤ C)
    (w : Join.inclRight A K ⋙ H = F) :
    joinDataRight (i ⋙ F) (Join.mapPair (𝟭 A) i ⋙ H)
      (by change i ⋙ (Join.inclRight A K ⋙ H) = i ⋙ F; rw [w]) =
    cojoinRestrict i (joinDataRight F H w) := by
  subst F
  rfl

def restrictJoined (right : Bool) (i : Cat.of J ⟶ Cat.of K) (F : K ⥤ C) :
    { H : Joined right (Cat.of K) (Cat.of A) ⥤ C //
        insert right (Cat.of K) (Cat.of A) ⋙ H = F } →
    { H : Joined right (Cat.of J) (Cat.of A) ⥤ C //
        insert right (Cat.of J) (Cat.of A) ⋙ H = i.toFunctor ⋙ F } :=
  fun H => ⟨joinedMap right i.toFunctor (𝟭 A) ⋙ H.val, by
    have w := insert_joinedMap right (J := Cat.of J) (K := Cat.of K)
      (A := Cat.of A) (B := Cat.of A) i.toFunctor (𝟭 A)
    exact (congrArg (fun T => T ⋙ H.val) w).trans (congrArg (fun T => i.toFunctor ⋙ T) H.property)⟩

lemma restrictJoined_right_bijective {i : J ⥤ K} {F : K ⥤ C} (h : RightUP i F) :
    Function.Bijective (restrictJoined (A := A) true i.toCatHom F) := by
  constructor
  · intro H H' eq
    have hEq := congrArg Subtype.val eq
    change Join.mapPair i (𝟭 A) ⋙ H.val = Join.mapPair i (𝟭 A) ⋙ H'.val at hEq
    have r : Join.inclRight K A ⋙ H.val = Join.inclRight K A ⋙ H'.val :=
      congrArg (fun T => Join.inclRight J A ⋙ T) hEq
    obtain ⟨H,w⟩ := H
    obtain ⟨H',w'⟩ := H'
    change Join.inclLeft K A ⋙ H = F at w
    change Join.inclLeft K A ⋙ H' = F at w'
    change Join.inclRight K A ⋙ H = Join.inclRight K A ⋙ H' at r
    apply Subtype.ext
    refine join_ext (w.trans w'.symm) r ?_
    have eqData : HEq (joinRestrict i (joinDataLeft F H w))
        (joinRestrict i (joinDataLeft F H' w')) := by
      exact (heq_of_eq (left_restrict_data i F H w).symm).trans
        ((dep_congr (fun T => joinDataLeft (i ⋙ F) T.val T.property) eq).trans
          (heq_of_eq (left_restrict_data i F H' w')))
    intro k a
    refine (left_data_heq F H w k a).trans ?_
    refine HEq.trans ?_ (left_data_heq F H' w' k a).symm
    exact joinRestrict_heq h r eqData k a
  · rintro ⟨H,w⟩
    change Join.inclLeft J A ⋙ H = i ⋙ F at w
    obtain ⟨α, hα⟩ := (joinRestrict_bijective h).2 (joinDataLeft _ H w)
    refine ⟨⟨Join.mkFunctor F (Join.inclRight J A ⋙ H) α, rfl⟩, ?_⟩
    apply Subtype.ext
    refine join_ext w.symm rfl ?_
    intro j a
    change HEq (α.app (i.obj j, a)) (H.map (Join.edge j a))
    exact (dep_congr (fun τ => τ.app (j,a)) hα).trans (left_data_heq _ H w j a).symm

lemma restrictJoined_left_bijective {i : J ⥤ K} {F : K ⥤ C} (h : LeftUP i F) :
    Function.Bijective (restrictJoined (A := A) false i.toCatHom F) := by
  constructor
  · intro H H' eq
    have hEq := congrArg Subtype.val eq
    change Join.mapPair (𝟭 A) i ⋙ H.val = Join.mapPair (𝟭 A) i ⋙ H'.val at hEq
    have l : Join.inclLeft A K ⋙ H.val = Join.inclLeft A K ⋙ H'.val :=
      congrArg (fun T => Join.inclLeft A J ⋙ T) hEq
    obtain ⟨H,w⟩ := H
    obtain ⟨H',w'⟩ := H'
    change Join.inclRight A K ⋙ H = F at w
    change Join.inclRight A K ⋙ H' = F at w'
    change Join.inclLeft A K ⋙ H = Join.inclLeft A K ⋙ H' at l
    apply Subtype.ext
    refine join_ext l (w.trans w'.symm) ?_
    have eqData : HEq (cojoinRestrict i (joinDataRight F H w))
        (cojoinRestrict i (joinDataRight F H' w')) := by
      exact (heq_of_eq (right_restrict_data i F H w).symm).trans
        ((dep_congr (fun T => joinDataRight (i ⋙ F) T.val T.property) eq).trans
          (heq_of_eq (right_restrict_data i F H' w')))
    intro a k
    refine (right_data_heq F H w k a).trans ?_
    refine HEq.trans ?_ (right_data_heq F H' w' k a).symm
    exact cojoinRestrict_heq h l eqData a k
  · rintro ⟨H,w⟩
    change Join.inclRight A J ⋙ H = i ⋙ F at w
    obtain ⟨α, hα⟩ := (cojoinRestrict_bijective h).2 (joinDataRight _ H w)
    refine ⟨⟨Join.mkFunctor (Join.inclLeft A J ⋙ H) F α, rfl⟩, ?_⟩
    apply Subtype.ext
    refine join_ext rfl w.symm ?_
    intro a j
    change HEq (α.app (a, i.obj j)) (H.map (Join.edge a j))
    exact (dep_congr (fun τ => τ.app (a,j)) hα).trans (right_data_heq _ H w j a).symm

def sliceEquiv (right : Bool) (F : K ⥤ C) (n : SimplexCategoryᵒᵖ) :
    (slice right (J := Cat.of K) (nerveMap F)).obj n ≃
    { H : Joined right (Cat.of K) (Ord n) ⥤ C //
      insert right (Cat.of K) (Ord n) ⋙ H = F } where
  toFun v := ⟨fromNerve v.val, nerve_inj (by rw [nerve_map_comp, nerve_from, v.property])⟩
  invFun h := ⟨nerveMap h.val, by rw [← nerve_map_comp, h.property]⟩
  left_inv v := Subtype.ext (nerve_from _)
  right_inv h := Subtype.ext (from_nerve _)

lemma universal_of_bijective (right : Bool) (i : J ⥤ K) (F : K ⥤ C)
    (h : ∀ (A : Type) [SmallCategory A],
      Function.Bijective (restrictJoined (A := A) right i.toCatHom F)) :
    Universal right (J := Cat.of J) (K := Cat.of K) i (nerveMap F) := by
  let p := comparison right (J := Cat.of J) (K := Cat.of K) i (nerveMap F)
  have hp : IsIso p := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    apply (CategoryTheory.isIso_iff_bijective _).2
    let L := sliceEquiv right F n
    let R := sliceEquiv right (i ⋙ F) n
    have ht : ⇑(p.app n) = R.symm ∘ restrictJoined (A := Ord n) right i.toCatHom F ∘ L := by
      funext v
      apply Subtype.ext
      change _ = nerveMap (joinedMap right (J := Cat.of J) (K := Cat.of K) i (𝟭 (Ord n)) ⋙ fromNerve v.val)
      rw [nerve_map_comp, nerve_from]
      rfl
    rw [ht]
    exact R.symm.bijective.comp ((h (Ord n)).comp L.bijective)
  intro A B m hm
  exact inferInstanceAs (HasLiftingProperty m p)

lemma universal_right {i : J ⥤ K} {F : K ⥤ C} (h : RightUP i F) :
    Universal true (J := Cat.of J) (K := Cat.of K) i (nerveMap F) :=
  universal_of_bijective true i F (fun _ _ => restrictJoined_right_bijective h)

lemma universal_left {i : J ⥤ K} {F : K ⥤ C} (h : LeftUP i F) :
    Universal false (J := Cat.of J) (K := Cat.of K) i (nerveMap F) :=
  universal_of_bijective false i F (fun _ _ => restrictJoined_left_bijective h)

abbrev q00 : Sq := (0,0)
abbrev q01 : Sq := (0,1)
abbrev q10 : Sq := (1,0)
abbrev q11 : Sq := (1,1)

abbrev ht : q00 ⟶ q01 := sqHom (by decide)
abbrev hl : q00 ⟶ q10 := sqHom (by decide)
abbrev hb : q10 ⟶ q11 := sqHom (by decide)
abbrev hr : q01 ⟶ q11 := sqHom (by decide)
abbrev st : spanStart ⟶ spanRight := homOfLE (by decide)
abbrev sl : spanStart ⟶ spanLeft := homOfLE (by decide)
abbrev cb : cospanLeft ⟶ cospanEnd := homOfLE (by decide)
abbrev cr : cospanRight ⟶ cospanEnd := homOfLE (by decide)

lemma span_cases (q : SpanPart) : q = spanStart ∨ q = spanRight ∨ q = spanLeft := by
  obtain ⟨⟨i,j⟩,h⟩ := q
  fin_cases i <;> fin_cases j <;> first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl)
    | exact (h rfl).elim

lemma cospan_cases (q : CospanPart) : q = cospanRight ∨ q = cospanLeft ∨ q = cospanEnd := by
  obtain ⟨⟨i,j⟩,h⟩ := q
  fin_cases i <;> fin_cases j <;> first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl)
    | exact (h rfl).elim

local instance (q r : Sq) : Subsingleton (q ⟶ r) := by
  change Subsingleton ((q.1 ⟶ r.1) × (q.2 ⟶ r.2))
  infer_instance

@[simp] lemma span_map_top : spanInclusion.map st = ht := Subsingleton.elim _ _
@[simp] lemma span_map_left : spanInclusion.map sl = hl := Subsingleton.elim _ _
@[simp] lemma cospan_map_right : cospanInclusion.map cr = hr := Subsingleton.elim _ _
@[simp] lemma cospan_map_bottom : cospanInclusion.map cb = hb := Subsingleton.elim _ _

def toApex (q : Sq) : q ⟶ q11 :=
  sqHom ⟨Fin.le_last _, Fin.le_last _⟩

def fromBase (q : Sq) : q00 ⟶ q :=
  sqHom ⟨Fin.zero_le _, Fin.zero_le _⟩

lemma push_rightUP (F : Sq ⥤ C)
    (p : IsPushout (F.map ht) (F.map hl) (F.map hr) (F.map hb)) :
    RightUP spanInclusion F := by
  intro Z
  constructor
  · intro α β h
    have h01 : α.app q01 = β.app q01 := congrArg (fun τ => τ.app spanRight) h
    have h10 : α.app q10 = β.app q10 := congrArg (fun τ => τ.app spanLeft) h
    have fac (γ : F ⟶ (Functor.const Sq).obj Z) (q : Sq) :
        F.map (toApex q) ≫ γ.app q11 = γ.app q := by simpa using γ.naturality (toApex q)
    have h11 : α.app q11 = β.app q11 := p.hom_ext
      (by rw [show hr = toApex q01 from Subsingleton.elim _ _, fac, fac]; exact h01)
      (by rw [show hb = toApex q10 from Subsingleton.elim _ _, fac, fac]; exact h10)
    ext q
    rw [← fac α q, ← fac β q, h11]
  · intro α
    have ht' : F.map ht ≫ α.app spanRight = α.app spanStart := by
      have h := α.naturality st
      simp only [Functor.comp_map, span_map_top] at h
      exact h.trans (Category.comp_id _)
    have hl' : F.map hl ≫ α.app spanLeft = α.app spanStart := by
      have h := α.naturality sl
      simp only [Functor.comp_map, span_map_left] at h
      exact h.trans (Category.comp_id _)
    let t := p.desc (α.app spanRight) (α.app spanLeft) (ht'.trans hl'.symm)
    refine ⟨{ app := fun q => F.map (toApex q) ≫ t, naturality := ?_ }, ?_⟩
    · intro q r f
      dsimp
      rw [Category.comp_id, ← Category.assoc, ← Functor.map_comp]
      rfl
    · ext q
      rcases span_cases q with rfl | rfl | rfl
      · change F.map (toApex q00) ≫ t = α.app spanStart
        have he : ht ≫ hr = toApex q00 := Subsingleton.elim _ _
        have hdesc : F.map hr ≫ t = α.app spanRight := p.inl_desc _ _ _
        erw [← he, Functor.map_comp, Category.assoc, hdesc, ht']
      · exact p.inl_desc _ _ _
      · exact p.inr_desc _ _ _

lemma pull_leftUP (F : Sq ⥤ C)
    (p : IsPullback (F.map ht) (F.map hl) (F.map hr) (F.map hb)) :
    LeftUP cospanInclusion F := by
  intro Z
  constructor
  · intro α β h
    have h01 : α.app q01 = β.app q01 := congrArg (fun τ => τ.app cospanRight) h
    have h10 : α.app q10 = β.app q10 := congrArg (fun τ => τ.app cospanLeft) h
    have fac (γ : (Functor.const Sq).obj Z ⟶ F) (q : Sq) :
        γ.app q00 ≫ F.map (fromBase q) = γ.app q := by simpa using (γ.naturality (fromBase q)).symm
    have h00 : α.app q00 = β.app q00 := p.hom_ext
      (by rw [show ht = fromBase q01 from Subsingleton.elim _ _, fac, fac]; exact h01)
      (by rw [show hl = fromBase q10 from Subsingleton.elim _ _, fac, fac]; exact h10)
    ext q
    rw [← fac α q, ← fac β q, h00]
  · intro α
    have hr' : α.app cospanRight ≫ F.map hr = α.app cospanEnd := by
      have h := (α.naturality cr).symm
      simp only [Functor.comp_map, cospan_map_right] at h
      exact h.trans (Category.id_comp _)
    have hb' : α.app cospanLeft ≫ F.map hb = α.app cospanEnd := by
      have h := (α.naturality cb).symm
      simp only [Functor.comp_map, cospan_map_bottom] at h
      exact h.trans (Category.id_comp _)
    let t := p.lift (α.app cospanRight) (α.app cospanLeft) (hr'.trans hb'.symm)
    refine ⟨{ app := fun q => t ≫ F.map (fromBase q), naturality := ?_ }, ?_⟩
    · intro q r f
      dsimp
      rw [Category.id_comp, Category.assoc, ← Functor.map_comp]
      rfl
    · ext q
      rcases cospan_cases q with rfl | rfl | rfl
      · exact p.lift_fst _ _ _
      · exact p.lift_snd _ _ _
      · change t ≫ F.map (fromBase q11) = α.app cospanEnd
        have he : ht ≫ hr = fromBase q11 := Subsingleton.elim _ _
        have hlift : t ≫ F.map ht = α.app cospanRight := p.lift_fst _ _ _
        erw [← he, Functor.map_comp, ← Category.assoc, hlift, hr']

abbrev squareFunctor {P X Y Z : C} {f : P ⟶ X} {g : P ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}
    (w : f ≫ i = g ≫ j) : Sq ⥤ C :=
  Functor.uncurry.obj (ComposableArrows.mk₁
    (ComposableArrows.homMk₁ (F := ComposableArrows.mk₁ f) (G := ComposableArrows.mk₁ j) g i w))

@[simp] lemma square_top {P X Y Z : C} {f : P ⟶ X} {g : P ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}
    (w : f ≫ i = g ≫ j) : (squareFunctor w).map ht = f := by
  simp [squareFunctor, sqHom, ComposableArrows.mk₁] 

@[simp] lemma square_bottom {P X Y Z : C} {f : P ⟶ X} {g : P ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}
    (w : f ≫ i = g ≫ j) : (squareFunctor w).map hb = j := by
  simp [squareFunctor, sqHom, ComposableArrows.mk₁]

@[simp] lemma square_left {P X Y Z : C} {f : P ⟶ X} {g : P ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}
    (w : f ≫ i = g ≫ j) : (squareFunctor w).map hl = g := by
  simp [squareFunctor, sqHom, ComposableArrows.mk₁, ComposableArrows.homMk₁, ComposableArrows.homMk]

@[simp] lemma square_right {P X Y Z : C} {f : P ⟶ X} {g : P ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}
    (w : f ≫ i = g ≫ j) : (squareFunctor w).map hr = i := by
  simp [squareFunctor, sqHom, ComposableArrows.mk₁, ComposableArrows.homMk₁, ComposableArrows.homMk]

lemma square_span (S : SpanPart ⥤ C) {Z : C}
    {i : S.obj spanRight ⟶ Z} {j : S.obj spanLeft ⟶ Z}
    (w : S.map st ≫ i = S.map sl ≫ j) : spanInclusion ⋙ squareFunctor w = S := by
  apply Functor.hext
  · intro q
    rcases span_cases q with rfl | rfl | rfl <;> rfl
  · intro q r f
    rcases span_cases q with rfl | rfl | rfl <;> rcases span_cases r with rfl | rfl | rfl
    all_goals first
      | have e : f = 𝟙 _ := Subsingleton.elim _ _
        subst f
        simp
        rfl
      | have e : f = st := Subsingleton.elim _ _
        subst f
        exact heq_of_eq (square_top w)
      | have e : f = sl := Subsingleton.elim _ _
        subst f
        exact heq_of_eq (square_left w)
      | exact (by have h := leOfHom f; exact False.elim ((by decide : ¬ _ ≤ _) h))

lemma square_cospan (S : CospanPart ⥤ C) {P : C}
    {f : P ⟶ S.obj cospanRight} {g : P ⟶ S.obj cospanLeft}
    (w : f ≫ S.map cr = g ≫ S.map cb) : cospanInclusion ⋙ squareFunctor w = S := by
  apply Functor.hext
  · intro q
    rcases cospan_cases q with rfl | rfl | rfl <;> rfl
  · intro q r f'
    rcases cospan_cases q with rfl | rfl | rfl <;> rcases cospan_cases r with rfl | rfl | rfl
    all_goals first
      | have e : f' = 𝟙 _ := Subsingleton.elim _ _
        subst f'
        simp
        rfl
      | have e : f' = cr := Subsingleton.elim _ _
        subst f'
        exact heq_of_eq (square_right w)
      | have e : f' = cb := Subsingleton.elim _ _
        subst f'
        exact heq_of_eq (square_bottom w)
      | exact (by have h := leOfHom f'; exact False.elim ((by decide : ¬ _ ≤ _) h))

lemma push_square {P X Y Z : C} {f : P ⟶ X} {g : P ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}
    (p : IsPushout f g i j) : Push (nerveMap (squareFunctor p.w)) :=
  universal_right (push_rightUP _ (by
    simp only [square_top, square_left, square_right, square_bottom]
    exact p))

lemma pull_square {P X Y Z : C} {f : P ⟶ X} {g : P ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}
    (p : IsPullback f g i j) : Pull (nerveMap (squareFunctor p.w)) :=
  universal_left (pull_leftUP _ (by
    simp only [square_top, square_left, square_right, square_bottom]
    exact p))

def MonoEdges (C : Type) [SmallCategory C] : EdgeClass (nerve C) :=
  fun e => Mono e.hom

def EpiEdges (C : Type) [SmallCategory C] : EdgeClass (nerve C) :=
  fun e => Epi e.hom

@[simp] lemma mono_edge {x y : C} (f : x ⟶ y) :
    MonoEdges C (ComposableArrows.mk₁ f) ↔ Mono f := Iff.rfl

@[simp] lemma epi_edge {x y : C} (f : x ⟶ y) :
    EpiEdges C (ComposableArrows.mk₁ f) ↔ Epi f := Iff.rfl

@[simp] lemma nerve_edge (F : J ⥤ C) {x y : J} (f : x ⟶ y) :
    edge (nerveMap F) f = ComposableArrows.mk₁ (F.map f) :=
  nerveMap_app_mk₁ _ _

@[simp] lemma nerve_vertex (F : J ⥤ C) (x : J) :
    vertex (nerveMap F) x = ComposableArrows.mk₀ (F.obj x) :=
  nerveMap_app_mk₀ F x

lemma nerve_iso_of_inv {x y : Vertex (nerve C)} {f : Edge x y}
    (w : f.InvStruct) : IsIso (nerve.homEquiv f) :=
  IsIso.mk ⟨nerve.homEquiv w.inv,
    (nerve.homEquiv_comp w.homInvId).trans (nerve.homEquiv_id _),
    (nerve.homEquiv_comp w.invHomId).trans (nerve.homEquiv_id _)⟩

lemma mono_closed (C : Type) [SmallCategory C] : Closed (MonoEdges C) := by
  constructor
  · intro x y f ⟨w⟩
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective f
    haveI : IsIso f := by
      have h := nerve_iso_of_inv w
      rw [nerve.homEquiv_edgeMk] at h
      exact h
    change Mono f
    infer_instance
  · intro x y z f g h w mf mg
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective z
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective f
    obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective g
    obtain ⟨h, rfl⟩ := nerve.edgeMk_surjective h
    haveI : Mono f := mf
    haveI : Mono g := mg
    have eq : f ≫ g = h := by
      have eq := nerve.homEquiv_comp w
      simp only [nerve.homEquiv_edgeMk] at eq
      exact eq
    change Mono h
    rw [← eq]
    infer_instance

lemma epi_closed (C : Type) [SmallCategory C] : Closed (EpiEdges C) := by
  constructor
  · intro x y f ⟨w⟩
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective f
    haveI : IsIso f := by
      have h := nerve_iso_of_inv w
      rw [nerve.homEquiv_edgeMk] at h
      exact h
    change Epi f
    infer_instance
  · intro x y z f g h w ef eg
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective z
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective f
    obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective g
    obtain ⟨h, rfl⟩ := nerve.edgeMk_surjective h
    haveI : Epi f := ef
    haveI : Epi g := eg
    have eq : f ≫ g = h := by
      have eq := nerve.homEquiv_comp w
      simp only [nerve.homEquiv_edgeMk] at eq
      exact eq
    change Epi h
    rw [← eq]
    infer_instance

lemma zero_nerve {Z : C} (h : Limits.IsZero Z) : OMA.S_mo_481228.IsZero (X := nerve C) (ComposableArrows.mk₀ Z) := by
  let F := (Functor.const (Discrete PUnit.{1})).obj Z
  have eq : OMA.S_mo_481228.singleton (X := nerve C) (ComposableArrows.mk₀ Z) = nerveMap F := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    apply Functor.hext
    · intro j
      rfl
    · intro j k f
      change HEq (𝟙 Z) (𝟙 Z)
      rfl
  change Universal true _ _ ∧ Universal false _ _
  rw [eq]
  refine ⟨universal_right (i := emptyInclusion) (F := F) ?_,
    universal_left (i := emptyInclusion) (F := F) ?_⟩
  · intro z
    constructor
    · intro α β _
      ext x
      exact h.eq_of_src _ _
    · intro α
      refine ⟨{app := fun _ => h.to_ z, naturality := fun _ _ _ => h.eq_of_src _ _}, ?_⟩
      ext x
      exact x.as.elim
  · intro z
    constructor
    · intro α β _
      ext x
      exact h.eq_of_tgt _ _
    · intro α
      refine ⟨{app := fun _ => h.from_ z, naturality := fun _ _ _ => h.eq_of_tgt _ _}, ?_⟩
      ext x
      exact x.as.elim

section AbelianModel

variable [Abelian C]

lemma exact_pushout {P X Y Z : C} {f : P ⟶ X} {g : P ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}
    [Mono f] (hy : Limits.IsZero Y) (p : IsPushout f g i j) :
    IsPullback f g i j ∧ Epi i := by
  have hj : j = 0 := hy.eq_of_src _ _
  have w : f ≫ i = 0 := by rw [p.w, hj, comp_zero]
  have co : IsColimit (CokernelCofork.ofπ i w) := by
    refine CokernelCofork.IsColimit.ofπ i w
      (fun k hk => p.desc k 0 (by simpa using hk)) ?_ ?_
    · intro W k hk
      exact p.inl_desc _ _ _
    · intro W k hk m hm
      apply p.hom_ext
      · rw [hm, p.inl_desc]
      · exact hy.eq_of_src _ _
  haveI : Epi i := epi_of_isColimit_cofork co
  have ke := Abelian.monoIsKernelOfCokernel _ co
  refine ⟨⟨p.toCommSq, ⟨PullbackCone.isLimitAux' _ (fun s => ?_)⟩⟩, inferInstance⟩
  have ws : s.fst ≫ i = 0 := s.condition.trans (by simp only [hj, comp_zero])
  let t := ke.lift (KernelFork.ofι s.fst ws)
  have htf : t ≫ f = s.fst := ke.fac (KernelFork.ofι s.fst ws) WalkingParallelPair.zero
  refine ⟨t, htf, hy.eq_of_tgt _ _, ?_⟩
  intro m hm _
  exact (cancel_mono f).1 (hm.trans htf.symm)

lemma exact_pullback {P X Y Z : C} {f : P ⟶ X} {g : P ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}
    [Epi i] (hy : Limits.IsZero Y) (p : IsPullback f g i j) :
    IsPushout f g i j ∧ Mono f := by
  have hj : j = 0 := hy.eq_of_src _ _
  have w : f ≫ i = 0 := by rw [p.w, hj, comp_zero]
  have ke : IsLimit (KernelFork.ofι f w) := by
    refine KernelFork.IsLimit.ofι f w
      (fun k hk => p.lift k 0 (by simpa using hk)) ?_ ?_
    · intro W k hk
      exact p.lift_fst _ _ _
    · intro W k hk m hm
      apply p.hom_ext
      · rw [hm, p.lift_fst]
      · exact hy.eq_of_tgt _ _
  haveI : Mono f := mono_of_isLimit_fork ke
  have co := Abelian.epiIsCokernelOfKernel _ ke
  refine ⟨⟨p.toCommSq, ⟨PushoutCocone.isColimitAux' _ (fun s => ?_)⟩⟩, inferInstance⟩
  have ws : f ≫ s.inl = 0 := by rw [s.condition, show s.inr = 0 from hy.eq_of_src _ _, comp_zero]
  let t := co.desc (CokernelCofork.ofπ s.inl ws)
  have hti : i ≫ t = s.inl := co.fac (CokernelCofork.ofπ s.inl ws) WalkingParallelPair.one
  refine ⟨t, hti, hy.eq_of_src _ _, ?_⟩
  intro m hm _
  exact (cancel_epi i).1 (hm.trans hti.symm)

lemma exact_nerve (C : Type) [SmallCategory C] [Abelian C] :
    Exact (MonoEdges C) (EpiEdges C) := by
  letI : HasZeroObject C := Abelian.hasZeroObject
  letI : HasPushouts C := Abelian.hasPushouts
  letI : HasPullbacks C := Abelian.hasPullbacks
  refine ⟨mono_closed C, epi_closed C, ComposableArrows.mk₀ (0 : C),
    zero_nerve (isZero_zero C), ?_, ?_⟩
  · intro s ms
    let S := fromNerve s
    have eq : nerveMap S = s := nerve_from s
    rw [← eq] at ms
    let f := S.map st
    haveI : Mono f := by simpa [f] using ms
    let g := S.map sl
    let p := IsPushout.of_hasPushout f g
    let F := squareFunctor p.w
    refine ⟨nerveMap F, ?_, push_square p, ?_, ?_⟩
    · rw [← nerve_map_comp, square_span S, eq]
    · change MonoEdges C (edge (nerveMap F) hb)
      rw [nerve_edge, mono_edge]
      change Mono ((squareFunctor p.w).map hb)
      rw [square_bottom]
      exact Abelian.mono_pushout_of_mono_f f g
    · intro hz
      have ey : S.obj spanLeft = 0 := by
        rw [← eq, nerve_vertex] at hz
        exact congrArg ComposableArrows.left hz
      have hy : Limits.IsZero (S.obj spanLeft) := by simpa only [ey] using (isZero_zero C)
      obtain ⟨pb, e⟩ := exact_pushout hy p
      refine ⟨pull_square pb, ?_⟩
      change EpiEdges C (edge (nerveMap F) hr)
      rw [nerve_edge, epi_edge]
      change Epi ((squareFunctor p.w).map hr)
      rw [square_right]
      exact e
  · intro s es
    let S := fromNerve s
    have eq : nerveMap S = s := nerve_from s
    rw [← eq] at es
    let i := S.map cr
    haveI : Epi i := by simpa [i] using es
    let j := S.map cb
    let p := IsPullback.of_hasPullback i j
    let F := squareFunctor p.w
    refine ⟨nerveMap F, ?_, pull_square p, ?_, ?_⟩
    · rw [← nerve_map_comp, square_cospan S, eq]
    · change EpiEdges C (edge (nerveMap F) hl)
      rw [nerve_edge, epi_edge]
      change Epi ((squareFunctor p.w).map hl)
      rw [square_left]
      exact Abelian.epi_pullback_of_epi_f i j
    · intro hz
      have ey : S.obj cospanLeft = 0 := by
        rw [← eq, nerve_vertex] at hz
        exact congrArg ComposableArrows.left hz
      have hy : Limits.IsZero (S.obj cospanLeft) := by simpa only [ey] using (isZero_zero C)
      obtain ⟨po, m⟩ := exact_pullback hy p
      refine ⟨push_square po, ?_⟩
      change MonoEdges C (edge (nerveMap F) ht)
      rw [nerve_edge, mono_edge]
      change Mono ((squareFunctor p.w).map ht)
      rw [square_top]
      exact m

end AbelianModel

def cubeFunctor {F G : Sq ⥤ C} (α : F ⟶ G) : Sq × Fin 2 ⥤ C :=
  CategoryTheory.Prod.swap Sq (Fin 2) ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ α)

@[simp] lemma cube_face_zero {F G : Sq ⥤ C} (α : F ⟶ G) :
    face 0 ⋙ cubeFunctor α = F := by
  apply Functor.hext
  · intro _; rfl
  intro q r f
  change HEq (𝟙 (F.obj q) ≫ F.map f) (F.map f)
  rw [Category.id_comp]

@[simp] lemma cube_face_one {F G : Sq ⥤ C} (α : F ⟶ G) :
    face 1 ⋙ cubeFunctor α = G := by
  apply Functor.hext
  · intro _; rfl
  intro q r f
  change HEq (𝟙 (G.obj q) ≫ G.map f) (G.map f)
  rw [Category.id_comp]

lemma cube_component {F G : Sq ⥤ C} (α : F ⟶ G) (q : Sq) :
    component (nerveMap (cubeFunctor α)) q = ComposableArrows.mk₁ (α.app q) := by
  unfold component
  rw [nerve_edge]
  congr 1
  change α.app q ≫ G.map (𝟙 q) = α.app q
  simp

section Counterexample

variable [Abelian C]

lemma biprod_square [HasZeroObject C] (V : C) [HasBinaryBiproduct V V] :
    IsPushout (0 : (0 : C) ⟶ V) (0 : (0 : C) ⟶ V) biprod.inl biprod.inr := by
  refine ⟨⟨by simp⟩, ⟨PushoutCocone.isColimitAux' _ (fun s => ?_)⟩⟩
  exact ⟨biprod.desc s.inl s.inr, biprod.inl_desc _ _, biprod.inr_desc _ _,
    fun {m} hm hn => biprod.hom_ext' m _ (hm.trans (biprod.inl_desc _ _).symm)
      (hn.trans (biprod.inr_desc _ _).symm)⟩

lemma not_mono_fold (V : C) [HasBinaryBiproduct V V] (hV : (𝟙 V : V ⟶ V) ≠ 0) :
    ¬ Mono (biprod.desc (𝟙 V) (𝟙 V)) := by
  intro h
  have equal : (biprod.inl : V ⟶ V ⊞ V) = biprod.inr :=
    (cancel_mono (biprod.desc (𝟙 V) (𝟙 V))).1 (by simp)
  have contra := congrArg (fun m : V ⟶ V ⊞ V => m ≫ biprod.fst) equal
  exact hV (by simpa using contra)

lemma fail (V : C) (hV : (𝟙 V : V ⟶ V) ≠ 0)
    (H : type_of% @OMA.S_mo_481228.main) : False := by
  letI : HasZeroObject C := Abelian.hasZeroObject
  let p := biprod_square V
  let F := squareFunctor p.w
  let G := (Functor.const Sq).obj V
  let fold : V ⊞ V ⟶ V := biprod.desc (𝟙 V) (𝟙 V)
  let fold' : F.obj q11 ⟶ V := fold
  let α : F ⟶ G :=
    { app := fun q => F.map (toApex q) ≫ fold'
      naturality := by
        intro q r f
        dsimp [G]
        rw [Category.comp_id, ← Category.assoc, ← Functor.map_comp]
        rfl }
  have PushF : Push (nerveMap F) := push_square p
  have PushG : Push (nerveMap G) :=
    universal_right (push_rightUP G (IsPushout.of_id_fst (f := 𝟙 V)))
  have conclusion := H (nerve C) (MonoEdges C) (EpiEdges C) (exact_nerve C)
    (nerveMap (cubeFunctor α))
    (by rwa [← nerve_map_comp, cube_face_zero])
    (by rwa [← nerve_map_comp, cube_face_one])
    (by
      intro q
      rw [cube_component, mono_edge]
      rcases span_cases q with rfl | rfl | rfl
      · change Mono (F.map (toApex q00) ≫ fold)
        constructor
        intro Z f g _
        with_unfolding_all exact (isZero_zero C).eq_of_tgt f g
      · change Mono (F.map (toApex q01) ≫ fold)
        rw [show toApex q01 = hr from Subsingleton.elim _ _, show F.map hr = biprod.inl from square_right _]
        have hf : (biprod.inl : V ⟶ V ⊞ V) ≫ fold = 𝟙 V := by simp [fold]
        exact hf.symm ▸ (inferInstance : Mono (𝟙 V))
      · change Mono (F.map (toApex q10) ≫ fold)
        rw [show toApex q10 = hb from Subsingleton.elim _ _, show F.map hb = biprod.inr from square_bottom _]
        have hf : (biprod.inr : V ⟶ V ⊞ V) ≫ fold = 𝟙 V := by simp [fold]
        exact hf.symm ▸ (inferInstance : Mono (𝟙 V)))
  rw [cube_component, mono_edge] at conclusion
  have h : α.app q11 = fold := by
    change F.map (toApex q11) ≫ fold' = fold'
    have eq := F.map_id q11
    rw [show toApex q11 = 𝟙 q11 from Subsingleton.elim _ _, eq, Category.id_comp]
  exact not_mono_fold V hV (show Mono fold from h ▸ conclusion)

end Counterexample

open FGModuleCat in
lemma small_counterexample (H : type_of% @OMA.S_mo_481228.main) : False := by
  let D := FGModuleCat.{0} ℚ
  let C := SmallModel.{0} D
  let e := (equivSmallModel.{0} D).symm
  letI : Preadditive C := Preadditive.ofFullyFaithful e.fullyFaithfulFunctor
  letI : HasFiniteProducts C :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  letI : Abelian C := abelianOfEquivalence e.functor
  letI : e.inverse.Additive := e.additive_inverse_of_FullyFaithful
  let W : D := FGModuleCat.of ℚ ℚ
  have hW : (𝟙 W : W ⟶ W) ≠ 0 := by
    intro eq
    have eq' := ConcreteCategory.congr_hom eq (1 : ℚ)
    exact one_ne_zero eq'
  apply fail (e.inverse.obj W) _ H
  intro h
  apply hW
  exact e.inverse.map_injective (by simpa using h)

end
end OMA.P_mo_481228

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481228.main) :=
  OMA.P_mo_481228.small_counterexample
