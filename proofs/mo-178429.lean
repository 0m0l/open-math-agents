import OMAStatements.S_mo_178429
import Mathlib

-- Problem: mo-178429
-- Upstream: https://mathoverflow.net/questions/178429
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_178429
open OMA.S_mo_178429

lemma extLim {J K : SmallCat} {G : CatFunctor J K} (L : LimitCone G)
    {W : K.Obj} {a b : K.Hom W L.apex}
    (h : ∀ j, K.comp (L.proj j) a = K.comp (L.proj j) b) : a = b := by
  have c : ∀ {i j} (u : J.Hom i j),
      K.comp (G.map u) (K.comp (L.proj i) b) = K.comp (L.proj j) b := by
    intro i j u
    rw [← K.comp_assoc, L.comm]
  exact (L.lift_uniq W _ c a h).trans (L.lift_uniq W _ c b (fun _ => rfl)).symm

lemma isoComp {K : SmallCat} {X Y Z : K.Obj} {a : K.Hom X Y} {b : K.Hom Y Z}
    (ha : IsIso K a) (hb : IsIso K b) : IsIso K (K.comp b a) := by
  obtain ⟨f, hf, hf'⟩ := ha
  obtain ⟨g, hg, hg'⟩ := hb
  refine ⟨K.comp f g, ?_, ?_⟩
  · rw [K.comp_assoc, ← K.comp_assoc g, hg, K.id_comp, hf]
  · rw [K.comp_assoc, ← K.comp_assoc a, hf', K.id_comp, hg']

lemma limIso {J K : SmallCat} {F G : CatFunctor J K}
    (A : LimitCone F) (B : LimitCone G) (s : NatIso F G) :
    ∃ t : K.Hom A.apex B.apex, IsIso K t := by
  let a := fun i => K.comp (s.hom i) (A.proj i)
  let b := fun i => K.comp (s.inv i) (B.proj i)
  have ha : ∀ {i j} (u : J.Hom i j), K.comp (G.map u) (a i) = a j := by
    intro i j u
    dsimp [a]
    rw [← K.comp_assoc, s.nat, K.comp_assoc, A.comm]
  have hb : ∀ {i j} (u : J.Hom i j), K.comp (F.map u) (b i) = b j := by
    intro i j u
    dsimp [b]
    calc
      _ = K.comp (K.comp (s.inv j) (s.hom j)) (K.comp (F.map u)
          (K.comp (s.inv i) (B.proj i))) := by rw [s.inv_hom, K.id_comp]
      _ = _ := by
        rw [K.comp_assoc, ← K.comp_assoc (s.hom j), ← s.nat, K.comp_assoc (G.map u),
          ← K.comp_assoc (s.hom i), s.hom_inv, K.id_comp, B.comm]
  refine ⟨B.lift _ a ha, A.lift _ b hb, ?_, ?_⟩
  · apply extLim A
    intro i
    rw [K.comp_id, ← K.comp_assoc, A.lift_proj _ _ hb]
    dsimp [b]
    rw [K.comp_assoc, B.lift_proj _ _ ha]
    dsimp [a]
    rw [← K.comp_assoc, s.inv_hom, K.id_comp]
  · apply extLim B
    intro i
    rw [K.comp_id, ← K.comp_assoc, B.lift_proj _ _ ha]
    dsimp [a]
    rw [K.comp_assoc, A.lift_proj _ _ hb]
    dsimp [b]
    rw [← K.comp_assoc, s.hom_inv, K.id_comp]

lemma lp {J K : SmallCat} {G : CatFunctor J K} (L : LimitCone G)
    {W : K.Obj} {legs : (j : J.Obj) → K.Hom W (G.obj j)}
    {h : ∀ {i j} (u : J.Hom i j), K.comp (G.map u) (legs i) = legs j}
    (j : J.Obj) : K.comp (L.proj j) (L.lift W legs h) = legs j :=
  L.lift_proj W legs h j

lemma eventual {E : DirectedPoset} (X : DirDiagram E) {i j : E.Elem}
    {x : X.obj i} {y : X.obj j} (h : dirInj X i x = dirInj X j y) :
    DirRel X ⟨i,x⟩ ⟨j,y⟩ := by
  let s : Setoid (Sigma X.obj) := {
    r := DirRel X
    iseqv := by
      constructor
      · intro p
        exact ⟨_, E.le_refl p.1, E.le_refl p.1, rfl⟩
      · rintro p q ⟨k,a,b,hk⟩
        exact ⟨k,b,a,hk.symm⟩
      · rintro p q r ⟨k,a,b,hk⟩ ⟨l,c,d,hl⟩
        obtain ⟨m,u,v⟩ := E.directed k l
        refine ⟨m,E.le_trans a u,E.le_trans d v,?_⟩
        rw [X.map_comp a u, hk, ← X.map_comp b u, X.map_comp c v, hl, ← X.map_comp d v] }
  exact Quotient.exact (s := s) h

lemma advance {E : DirectedPoset} (X : DirDiagram E) {i j : E.Elem}
    (a : E.le i j) (x : X.obj i) : dirInj X j (X.map a x) = dirInj X i x :=
  Quot.sound ⟨j,E.le_refl j,a,X.map_id j _⟩

abbrev truth : SmallCat where
  Obj := Prop
  Hom := fun p q => PLift (p → q)
  id := fun _ => ⟨id⟩
  comp := fun g f => ⟨fun h => g.down (f.down h)⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

def meet {J : SmallCat} (G : CatFunctor J truth) : LimitCone G where
  apex := ∀ j, G.obj j
  proj := fun j => ⟨fun h => h j⟩
  comm := fun _ => rfl
  lift := fun _ f _ => ⟨fun h j => (f j).down h⟩
  lift_proj := fun _ _ _ _ => rfl
  lift_uniq := fun _ _ _ _ _ => rfl

def joinAll {J : SmallCat} (G : CatFunctor J truth) : ColimitCocone G where
  apex := ∃ j, G.obj j
  inj := fun j => ⟨fun h => ⟨j,h⟩⟩
  comm := fun _ => rfl
  desc := fun _ f _ => ⟨fun h => h.elim fun j hj => (f j).down hj⟩
  desc_inj := fun _ _ _ _ => rfl
  desc_uniq := fun _ _ _ _ _ => rfl

def valAt (d : Bool) : SpanObj → Prop
  | .mid => False
  | .left => d = true
  | .right => d = false

def exampleF : CatFunctor (prodCat discBoolCat spanCat) truth where
  obj := fun p => valAt p.1 p.2
  map := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨⟨h⟩,v⟩
    change i = j at h
    subst j
    change SpanHom x y at v
    cases v
    · exact ⟨id⟩
    · exact ⟨False.elim⟩
    · exact ⟨False.elim⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

theorem assemble : (∀ (D E K : SmallCat) (F : CatFunctor (prodCat D E) K)
      (L : (e : E.Obj) → LimitCone (sliceLeft F e))
      (CL : ColimitCocone (limFunctor F L))
      (C : (d : D.Obj) → ColimitCocone (sliceRight F d))
      (LC : LimitCone (colimFunctor F C)),
      ∃ α : K.Hom CL.apex LC.apex,
        (∀ (d : D.Obj) (e : E.Obj),
          K.comp (LC.proj d) (K.comp α (CL.inj e)) =
          K.comp ((C d).inj e) ((L e).proj d)) ∧
        (∀ β : K.Hom CL.apex LC.apex,
          (∀ (d : D.Obj) (e : E.Obj),
            K.comp (LC.proj d) (K.comp β (CL.inj e)) =
            K.comp ((C d).inj e) ((L e).proj d)) → β = α)) := by
  intro D E K F L CL C LC
  let legs := fun (e : E.Obj) (d : D.Obj) => K.comp ((C d).inj e) ((L e).proj d)
  have hc (e : E.Obj) : ∀ {i j} (u : D.Hom i j),
      K.comp ((colimFunctor F C).map u) (legs e i) = legs e j := by
    intro i j u
    dsimp [legs, colimFunctor]
    generalize_proofs
    erw [← K.comp_assoc, (C i).desc_inj, K.comp_assoc, (L e).comm u]
    all_goals assumption
  let a := fun e => LC.lift (L e).apex (legs e) (hc e)
  have ha : ∀ {i j} (u : E.Hom i j),
      K.comp (a j) ((limFunctor F L).map u) = a i := by
    intro i j u
    apply extLim LC
    intro d
    dsimp [a, limFunctor]
    erw [← K.comp_assoc, LC.lift_proj, LC.lift_proj]
    dsimp [legs]
    generalize_proofs
    erw [K.comp_assoc, (L j).lift_proj, ← K.comp_assoc, (C d).comm u]
    all_goals first | rfl | assumption
  refine ⟨CL.desc LC.apex a ha, ?_, ?_⟩
  · intro d e
    erw [CL.desc_inj]
    exact LC.lift_proj _ _ (hc e) d
  · intro b hb
    apply CL.desc_uniq
    intro e
    exact LC.lift_uniq _ _ (hc e) _ (fun d => hb d e)

theorem swap : (∀ (D E K : SmallCat) (G : CatFunctor (prodCat D E) K)
      (L : (e : E.Obj) → LimitCone (sliceLeft G e))
      (LL : LimitCone (limFunctor G L))
      (R : (d : D.Obj) → LimitCone (sliceRight G d))
      (RR : LimitCone (limRightFunctor G R)),
      ∃ φ : K.Hom RR.apex LL.apex,
        IsIso K φ ∧
        ∀ (d : D.Obj) (e : E.Obj),
          K.comp ((L e).proj d) (K.comp (LL.proj e) φ) =
          K.comp ((R d).proj e) (RR.proj d)) := by
  intro D E K G L LL R RR
  have cr {i j} (u : D.Hom i j) (e : E.Obj) :=
    congrArg (K.comp ((R j).proj e)) (RR.comm u)
  have cl {i j} (u : E.Hom i j) (d : D.Obj) :=
    congrArg (K.comp ((L j).proj d)) (LL.comm u)
  dsimp [limRightFunctor] at cr
  dsimp [limFunctor] at cl
  replace cr : ∀ {i j} (u : D.Hom i j) (e : E.Obj), K.comp (K.comp ((sliceLeft G e).map u) ((R i).proj e)) (RR.proj i) = K.comp ((R j).proj e) (RR.proj j) := by
    intro i j u e
    have h := cr u e
    generalize_proofs at h
    erw [← K.comp_assoc, (R j).lift_proj] at h
    all_goals first | exact h | assumption
  replace cl : ∀ {i j} (u : E.Hom i j) (d : D.Obj), K.comp (K.comp ((sliceRight G d).map u) ((L i).proj d)) (LL.proj i) = K.comp ((L j).proj d) (LL.proj j) := by
    intro i j u d
    have h := cl u d
    generalize_proofs at h
    erw [← K.comp_assoc, (L j).lift_proj] at h
    all_goals first | exact h | assumption
  let a := fun e => (L e).lift RR.apex (fun d => K.comp ((R d).proj e) (RR.proj d))
    (by intro i j u; erw [← K.comp_assoc]; exact cr u e)
  let b := fun d => (R d).lift LL.apex (fun e => K.comp ((L e).proj d) (LL.proj e))
    (by intro i j u; erw [← K.comp_assoc]; exact cl u d)
  have ha : ∀ {i j} (u : E.Hom i j), K.comp ((limFunctor G L).map u) (a i) = a j := by
    intro i j u
    apply extLim (L j)
    intro d
    dsimp [limFunctor, a]
    generalize_proofs
    erw [← K.comp_assoc, lp (L j) _, K.comp_assoc, lp (L i) _,
      ← K.comp_assoc, (R d).comm u, lp (L j) _]
    all_goals first | rfl | assumption
  have hb : ∀ {i j} (u : D.Hom i j), K.comp ((limRightFunctor G R).map u) (b i) = b j := by
    intro i j u
    apply extLim (R j)
    intro e
    dsimp [limRightFunctor, b]
    generalize_proofs
    erw [← K.comp_assoc, lp (R j) _, K.comp_assoc, lp (R i) _,
      ← K.comp_assoc, (L e).comm u, lp (R j) _]
    all_goals first | rfl | assumption
  refine ⟨LL.lift _ a ha, ⟨RR.lift _ b hb, ?_, ?_⟩, ?_⟩
  · apply extLim RR
    intro d
    erw [K.comp_id, ← K.comp_assoc, RR.lift_proj _ _ hb]
    apply extLim (R d)
    intro e
    dsimp [b, a]
    generalize_proofs
    erw [← K.comp_assoc, lp (R d) _, K.comp_assoc, LL.lift_proj _ _ ha, lp (L e) _]
    all_goals first | rfl | assumption
  · apply extLim LL
    intro e
    erw [K.comp_id, ← K.comp_assoc, LL.lift_proj _ _ ha]
    apply extLim (L e)
    intro d
    dsimp [a, b]
    generalize_proofs
    erw [← K.comp_assoc, lp (L e) _, K.comp_assoc, RR.lift_proj _ _ hb, lp (R d) _]
    all_goals first | rfl | assumption
  · intro d e
    dsimp [a]
    generalize_proofs
    erw [LL.lift_proj _ _ ha, lp (L e) _]

theorem criterion : (∀ (D E K : SmallCat) (F : CatFunctor (prodCat D E) K)
      (FR : CatFunctor (prodCat D (opCat E)) K)
      (L : (e : E.Obj) → LimitCone (sliceLeft F e))
      (CL : ColimitCocone (limFunctor F L))
      (C : (d : D.Obj) → ColimitCocone (sliceRight F d))
      (LC : LimitCone (colimFunctor F C))
      (LR : (e : E.Obj) → LimitCone (sliceLeft FR e))
      (LLR : LimitCone (limFunctor FR LR))
      (RR : (d : D.Obj) → LimitCone (sliceRight FR d))
      (_RRR : LimitCone (limRightFunctor FR RR)),
      NatIso (colimFunctor F C) (limRightFunctor FR RR) →
      (∃ ψ : K.Hom CL.apex LLR.apex, IsIso K ψ) →
      ∃ θ : K.Hom CL.apex LC.apex, IsIso K θ) := by
  intro D E K F FR L CL C LC LR LLR RR RRR s h
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, ⟨q', hq, hq'⟩, _⟩ := swap D (opCat E) K FR LR LLR RR RRR
  obtain ⟨r, r', hr, hr'⟩ := limIso LC RRR s
  have iq : IsIso K q' := ⟨q, hq', hq⟩
  have ir : IsIso K r' := ⟨r, hr', hr⟩
  exact ⟨_, isoComp (isoComp hp iq) ir⟩

theorem filtered : (∀ (E : DirectedPoset),
      IsTypeBijective (fun _ : DirColim (dirUnit E) => ()) ∧
      (∀ (X Y : DirDiagram E),
        IsTypeBijective (Quot.lift
          (fun p : Sigma (dirProd X Y).obj => (dirInj X p.1 p.2.1, dirInj Y p.1 p.2.2))
          (fun p q (hrel : DirRel (dirProd X Y) p q) =>
            let ⟨e, h1, h2, heq⟩ := hrel
            Prod.ext
              (Quot.sound (r := DirRel X) ⟨e, h1, h2, congrArg Prod.fst heq⟩)
              (Quot.sound (r := DirRel Y) ⟨e, h1, h2, congrArg Prod.snd heq⟩)))) ∧
      (∀ (X Y : DirDiagram E) (f g : DirNatTrans X Y),
        IsTypeBijective (Quot.lift
          (fun p : Sigma (dirEqDiag f g).obj =>
            (⟨dirInj X p.1 p.2.1,
              by change dirInj Y p.1 (f.app p.1 p.2.1) = dirInj Y p.1 (g.app p.1 p.2.1)
                 rw [p.2.2]⟩ :
              { x : DirColim X // dirColimMap f x = dirColimMap g x }))
          (fun p q (hrel : DirRel (dirEqDiag f g) p q) =>
            let ⟨e, h1, h2, heq⟩ := hrel
            Subtype.ext (Quot.sound (r := DirRel X) ⟨e, h1, h2, congrArg Subtype.val heq⟩))))) := by
  intro E
  refine ⟨⟨?_, fun _ => ⟨dirInj _ E.nonempty (), rfl⟩⟩, ?_, ?_⟩
  · intro x y _
    induction x using Quot.inductionOn with
    | _ p =>
      induction y using Quot.inductionOn with
      | _ q =>
        obtain ⟨k,a,b⟩ := E.directed p.1 q.1
        exact Quot.sound ⟨k,a,b,rfl⟩
  · intro X Y
    constructor
    · intro x y
      refine Quot.inductionOn x ?_
      rintro ⟨i,x₁,y₁⟩
      refine Quot.inductionOn y ?_
      rintro ⟨j,x₂,y₂⟩ h
      change (dirInj X i x₁, dirInj Y i y₁) = (dirInj X j x₂, dirInj Y j y₂) at h
      obtain ⟨k,a,b,hk⟩ := eventual X (congrArg Prod.fst h)
      obtain ⟨l,c,d,hl⟩ := eventual Y (congrArg Prod.snd h)
      obtain ⟨m,u,v⟩ := E.directed k l
      refine Quot.sound ⟨m,E.le_trans a u,E.le_trans b u,Prod.ext ?_ ?_⟩
      · exact (X.map_comp a u _).trans ((congrArg (X.map u) hk).trans (X.map_comp b u _).symm)
      · exact (Y.map_comp c v _).trans ((congrArg (Y.map v) hl).trans (Y.map_comp d v _).symm)
    · rintro ⟨x,y⟩
      refine Quot.inductionOn x ?_
      rintro ⟨i,a⟩
      refine Quot.inductionOn y ?_
      rintro ⟨j,b⟩
      obtain ⟨k,u,v⟩ := E.directed i j
      exact ⟨dirInj (dirProd X Y) k (X.map u a,Y.map v b), Prod.ext (advance X u a) (advance Y v b)⟩
  · intro X Y f g
    constructor
    · intro x y
      refine Quot.inductionOn x ?_
      rintro ⟨i,a⟩
      refine Quot.inductionOn y ?_
      rintro ⟨j,b⟩ h
      have hh : dirInj X i a.val = dirInj X j b.val := congrArg Subtype.val h
      obtain ⟨k,u,v,hk⟩ := eventual X hh
      exact Quot.sound ⟨k,u,v,Subtype.ext hk⟩
    · rintro ⟨x,h⟩
      revert h
      refine Quot.inductionOn x ?_
      rintro ⟨i,a⟩ h
      change dirInj Y i (f.app i a) = dirInj Y i (g.app i a) at h
      obtain ⟨k,u,v,hk⟩ := eventual Y h
      have eq : f.app k (X.map u a) = g.app k (X.map u a) := by
        rw [f.nat, g.nat]
        exact hk
      exact ⟨dirInj (dirEqDiag f g) k ⟨X.map u a,eq⟩, Subtype.ext (advance X u a)⟩

theorem counter : (∃ (K : SmallCat) (F : CatFunctor (prodCat discBoolCat spanCat) K)
      (L : (e : SpanObj) → LimitCone (sliceLeft F e))
      (CL : ColimitCocone (limFunctor F L))
      (C : (d : Bool) → ColimitCocone (sliceRight F d))
      (LC : LimitCone (colimFunctor F C)),
      (∀ (d1 d2 : Bool), F.obj (d1, SpanObj.mid) = F.obj (d2, SpanObj.mid)) ∧
      ∀ α : K.Hom CL.apex LC.apex,
        (∀ (d : Bool) (e : SpanObj),
          K.comp (LC.proj d) (K.comp α (CL.inj e)) =
          K.comp ((C d).inj e) ((L e).proj d)) →
        ¬ IsIso K α) := by
  let L := fun e => meet (sliceLeft exampleF e)
  let C := fun d => joinAll (sliceRight exampleF d)
  refine ⟨truth, exampleF, L, joinAll (limFunctor exampleF L), C,
    meet (colimFunctor exampleF C), fun _ _ => rfl, ?_⟩
  rintro a _ ⟨b,_,_⟩
  have inv : (∀ d : Bool, ∃ e : SpanObj, valAt d e) → ∃ e : SpanObj, ∀ d : Bool, valAt d e :=
    b.down
  obtain ⟨e,h⟩ := inv (by
    intro d
    cases d
    · exact ⟨.right,rfl⟩
    · exact ⟨.left,rfl⟩)
  cases e with
  | mid => exact h true
  | left => exact Bool.false_ne_true (h false)
  | right => exact Bool.false_ne_true (Eq.symm (h true))

end OMA.Aux_mo_178429
open OMA.Aux_mo_178429 in
theorem OMA.solution : type_of% @OMA.S_mo_178429.main := by
  exact ⟨assemble, swap, criterion, filtered, counter⟩
